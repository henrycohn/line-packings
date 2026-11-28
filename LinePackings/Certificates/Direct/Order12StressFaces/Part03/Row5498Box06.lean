module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5498 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5498_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5498Pattern row5498Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box5498_6_start : Option (Grid 12) := box5498_6_startRows.map Grid.ofRows
private theorem box5498_6_start_eq : (some (angleStart row5498Pattern row5498Cuts (206004498580110, 206373934487043))) = box5498_6_start := by decide +kernel

private def box5498_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_start.bind (run row5498Orientation.signs 8 0xb163716332612130b37676b33261b376b495))).map Grid.toRows)
private def box5498_6_gram0_run0 : Option (Grid 12) := box5498_6_gram0_run0Rows.map Grid.ofRows
private theorem box5498_6_gram0_run0_eq : (box5498_6_start.bind (run row5498Orientation.signs 8 0xb163716332612130b37676b33261b376b495)) = box5498_6_gram0_run0 := by decide +kernel

private def box5498_6_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram0_run0.bind (run row5498Orientation.signs 1 0xb163))).map Grid.toRows)
private def box5498_6_gram0_run8 : Option (Grid 12) := box5498_6_gram0_run8Rows.map Grid.ofRows
private theorem box5498_6_gram0_run8_eq : (box5498_6_gram0_run0.bind (run row5498Orientation.signs 1 0xb163)) = box5498_6_gram0_run8 := by decide +kernel

private theorem box5498_6_gram0_run : box5498_6_start.bind (run row5498Orientation.signs 9 0xb163716332612130b37676b33261b376b495) = box5498_6_gram0_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0xb163716332612130b37676b33261b376b495 box5498_6_gram0_run0_eq (box5498_6_gram0_run8_eq)

private def box5498_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram0_run8 0 0 2 8 (-113219021286511) false).map Grid.toRows)
private def box5498_6_gram0_left : Option (Grid 12) := box5498_6_gram0_leftRows.map Grid.ofRows
private theorem box5498_6_gram0_left_eq : splitChild? row5498Orientation.signs box5498_6_gram0_run8 0 0 2 8 (-113219021286511) false = box5498_6_gram0_left := by decide +kernel

private def box5498_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram0_run8 0 0 2 8 (-113219021286511) true).map Grid.toRows)
private def box5498_6_gram0_right : Option (Grid 12) := box5498_6_gram0_rightRows.map Grid.ofRows
private theorem box5498_6_gram0_right_eq : splitChild? row5498Orientation.signs box5498_6_gram0_run8 0 0 2 8 (-113219021286511) true = box5498_6_gram0_right := by decide +kernel

private def box5498_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram0_left.bind (run row5498Orientation.signs 8 0x60323261213032107263326121303210))).map Grid.toRows)
private def box5498_6_gram1_run0 : Option (Grid 12) := box5498_6_gram1_run0Rows.map Grid.ofRows
private theorem box5498_6_gram1_run0_eq : (box5498_6_gram0_left.bind (run row5498Orientation.signs 8 0x60323261213032107263326121303210)) = box5498_6_gram1_run0 := by decide +kernel

private theorem box5498_6_gram1_run : box5498_6_gram0_left.bind (run row5498Orientation.signs 8 0x60323261213032107263326121303210) = box5498_6_gram1_run0 :=
  box5498_6_gram1_run0_eq

private def box5498_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram1_run0 0 0 3 8 (113219021286510) false).map Grid.toRows)
private def box5498_6_gram1_left : Option (Grid 12) := box5498_6_gram1_leftRows.map Grid.ofRows
private theorem box5498_6_gram1_left_eq : splitChild? row5498Orientation.signs box5498_6_gram1_run0 0 0 3 8 (113219021286510) false = box5498_6_gram1_left := by decide +kernel

private def box5498_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram1_run0 0 0 3 8 (113219021286510) true).map Grid.toRows)
private def box5498_6_gram1_right : Option (Grid 12) := box5498_6_gram1_rightRows.map Grid.ofRows
private theorem box5498_6_gram1_right_eq : splitChild? row5498Orientation.signs box5498_6_gram1_run0 0 0 3 8 (113219021286510) true = box5498_6_gram1_right := by decide +kernel

private theorem box5498_6_gram2_run : box5498_6_gram1_left.bind (run row5498Orientation.signs 0 0x0) = box5498_6_gram1_left :=
  run_from_zero row5498Orientation.signs 0 box5498_6_gram1_left

private def box5498_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram1_left 0 0 2 8 (-159796477886777) false).map Grid.toRows)
private def box5498_6_gram2_left : Option (Grid 12) := box5498_6_gram2_leftRows.map Grid.ofRows
private theorem box5498_6_gram2_left_eq : splitChild? row5498Orientation.signs box5498_6_gram1_left 0 0 2 8 (-159796477886777) false = box5498_6_gram2_left := by decide +kernel

private def box5498_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram1_left 0 0 2 8 (-159796477886777) true).map Grid.toRows)
private def box5498_6_gram2_right : Option (Grid 12) := box5498_6_gram2_rightRows.map Grid.ofRows
private theorem box5498_6_gram2_right_eq : splitChild? row5498Orientation.signs box5498_6_gram1_left 0 0 2 8 (-159796477886777) true = box5498_6_gram2_right := by decide +kernel

private def box5498_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram2_left.bind (run row5498Orientation.signs 3 0xb28565828652))).map Grid.toRows)
private def box5498_6_gram3_run0 : Option (Grid 12) := box5498_6_gram3_run0Rows.map Grid.ofRows
private theorem box5498_6_gram3_run0_eq : (box5498_6_gram2_left.bind (run row5498Orientation.signs 3 0xb28565828652)) = box5498_6_gram3_run0 := by decide +kernel

private theorem box5498_6_gram3_run : box5498_6_gram2_left.bind (run row5498Orientation.signs 3 0xb28565828652) = box5498_6_gram3_run0 :=
  box5498_6_gram3_run0_eq

private def box5498_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram3_run0 0 0 3 8 (66641564686244) false).map Grid.toRows)
private def box5498_6_gram3_left : Option (Grid 12) := box5498_6_gram3_leftRows.map Grid.ofRows
private theorem box5498_6_gram3_left_eq : splitChild? row5498Orientation.signs box5498_6_gram3_run0 0 0 3 8 (66641564686244) false = box5498_6_gram3_left := by decide +kernel

private def box5498_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram3_run0 0 0 3 8 (66641564686244) true).map Grid.toRows)
private def box5498_6_gram3_right : Option (Grid 12) := box5498_6_gram3_rightRows.map Grid.ofRows
private theorem box5498_6_gram3_right_eq : splitChild? row5498Orientation.signs box5498_6_gram3_run0 0 0 3 8 (66641564686244) true = box5498_6_gram3_right := by decide +kernel

private def box5498_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram3_left.bind (run row5498Orientation.signs 1 0x5387))).map Grid.toRows)
private def box5498_6_gram4_run0 : Option (Grid 12) := box5498_6_gram4_run0Rows.map Grid.ofRows
private theorem box5498_6_gram4_run0_eq : (box5498_6_gram3_left.bind (run row5498Orientation.signs 1 0x5387)) = box5498_6_gram4_run0 := by decide +kernel

private theorem box5498_6_gram4_run : box5498_6_gram3_left.bind (run row5498Orientation.signs 1 0x5387) = box5498_6_gram4_run0 :=
  box5498_6_gram4_run0_eq

private def box5498_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram4_run0 0 0 2 3 (81195570124292) false).map Grid.toRows)
private def box5498_6_gram4_left : Option (Grid 12) := box5498_6_gram4_leftRows.map Grid.ofRows
private theorem box5498_6_gram4_left_eq : splitChild? row5498Orientation.signs box5498_6_gram4_run0 0 0 2 3 (81195570124292) false = box5498_6_gram4_left := by decide +kernel

private def box5498_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram4_run0 0 0 2 3 (81195570124292) true).map Grid.toRows)
private def box5498_6_gram4_right : Option (Grid 12) := box5498_6_gram4_rightRows.map Grid.ofRows
private theorem box5498_6_gram4_right_eq : splitChild? row5498Orientation.signs box5498_6_gram4_run0 0 0 2 3 (81195570124292) true = box5498_6_gram4_right := by decide +kernel

private def box5498_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram4_left.bind (run row5498Orientation.signs 7 0x3261532021635062613260322130))).map Grid.toRows)
private def box5498_6_gram5_run0 : Option (Grid 12) := box5498_6_gram5_run0Rows.map Grid.ofRows
private theorem box5498_6_gram5_run0_eq : (box5498_6_gram4_left.bind (run row5498Orientation.signs 7 0x3261532021635062613260322130)) = box5498_6_gram5_run0 := by decide +kernel

private theorem box5498_6_gram5_run : box5498_6_gram4_left.bind (run row5498Orientation.signs 7 0x3261532021635062613260322130) = box5498_6_gram5_run0 :=
  box5498_6_gram5_run0_eq

private def box5498_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram5_run0 0 0 2 8 (-183085206186910) false).map Grid.toRows)
private def box5498_6_gram5_left : Option (Grid 12) := box5498_6_gram5_leftRows.map Grid.ofRows
private theorem box5498_6_gram5_left_eq : splitChild? row5498Orientation.signs box5498_6_gram5_run0 0 0 2 8 (-183085206186910) false = box5498_6_gram5_left := by decide +kernel

private def box5498_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram5_run0 0 0 2 8 (-183085206186910) true).map Grid.toRows)
private def box5498_6_gram5_right : Option (Grid 12) := box5498_6_gram5_rightRows.map Grid.ofRows
private theorem box5498_6_gram5_right_eq : splitChild? row5498Orientation.signs box5498_6_gram5_run0 0 0 2 8 (-183085206186910) true = box5498_6_gram5_right := by decide +kernel

private def box5498_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram5_left.bind (run row5498Orientation.signs 8 0x53877583538283525387758383525382536265828652))).map Grid.toRows)
private def box5498_6_gram6_run0 : Option (Grid 12) := box5498_6_gram6_run0Rows.map Grid.ofRows
private theorem box5498_6_gram6_run0_eq : (box5498_6_gram5_left.bind (run row5498Orientation.signs 8 0x53877583538283525387758383525382536265828652)) = box5498_6_gram6_run0 := by decide +kernel

private def box5498_6_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram6_run0.bind (run row5498Orientation.signs 3 0x538775835382))).map Grid.toRows)
private def box5498_6_gram6_run8 : Option (Grid 12) := box5498_6_gram6_run8Rows.map Grid.ofRows
private theorem box5498_6_gram6_run8_eq : (box5498_6_gram6_run0.bind (run row5498Orientation.signs 3 0x538775835382)) = box5498_6_gram6_run8 := by decide +kernel

private theorem box5498_6_gram6_run : box5498_6_gram5_left.bind (run row5498Orientation.signs 11 0x53877583538283525387758383525382536265828652) = box5498_6_gram6_run8 :=
  run_from_eq row5498Orientation.signs 8 3 0x53877583538283525387758383525382536265828652 box5498_6_gram6_run0_eq (box5498_6_gram6_run8_eq)

def box5498_6_gram6 : Tree 12 := .close 11 0x53877583538283525387758383525382536265828652
private theorem box5498_6_gram6_checked : box5498_6_gram6.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box5498_6_gram6_run (by decide +kernel)

private def box5498_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram5_right.bind (run row5498Orientation.signs 8 0x71327231728532857583718353828132))).map Grid.toRows)
private def box5498_6_gram7_run0 : Option (Grid 12) := box5498_6_gram7_run0Rows.map Grid.ofRows
private theorem box5498_6_gram7_run0_eq : (box5498_6_gram5_right.bind (run row5498Orientation.signs 8 0x71327231728532857583718353828132)) = box5498_6_gram7_run0 := by decide +kernel

private theorem box5498_6_gram7_run : box5498_6_gram5_right.bind (run row5498Orientation.signs 8 0x71327231728532857583718353828132) = box5498_6_gram7_run0 :=
  box5498_6_gram7_run0_eq

def box5498_6_gram7 : Tree 12 := .close 8 0x71327231728532857583718353828132
private theorem box5498_6_gram7_checked : box5498_6_gram7.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box5498_6_gram7_run (by decide +kernel)

def box5498_6_gram5 : Tree 12 := .split 7 0x3261532021635062613260322130 2 8 (-183085206186910) box5498_6_gram6 box5498_6_gram7
private theorem box5498_6_gram5_checked : box5498_6_gram5.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box5498_6_gram5_run box5498_6_gram5_left_eq box5498_6_gram5_right_eq box5498_6_gram6_checked box5498_6_gram7_checked

private def box5498_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram4_right.bind (run row5498Orientation.signs 4 0x3210213032102130))).map Grid.toRows)
private def box5498_6_gram8_run0 : Option (Grid 12) := box5498_6_gram8_run0Rows.map Grid.ofRows
private theorem box5498_6_gram8_run0_eq : (box5498_6_gram4_right.bind (run row5498Orientation.signs 4 0x3210213032102130)) = box5498_6_gram8_run0 := by decide +kernel

private theorem box5498_6_gram8_run : box5498_6_gram4_right.bind (run row5498Orientation.signs 4 0x3210213032102130) = box5498_6_gram8_run0 :=
  box5498_6_gram8_run0_eq

private def box5498_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram8_run0 0 0 2 8 (-183085206186910) false).map Grid.toRows)
private def box5498_6_gram8_left : Option (Grid 12) := box5498_6_gram8_leftRows.map Grid.ofRows
private theorem box5498_6_gram8_left_eq : splitChild? row5498Orientation.signs box5498_6_gram8_run0 0 0 2 8 (-183085206186910) false = box5498_6_gram8_left := by decide +kernel

private def box5498_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram8_run0 0 0 2 8 (-183085206186910) true).map Grid.toRows)
private def box5498_6_gram8_right : Option (Grid 12) := box5498_6_gram8_rightRows.map Grid.ofRows
private theorem box5498_6_gram8_right_eq : splitChild? row5498Orientation.signs box5498_6_gram8_run0 0 0 2 8 (-183085206186910) true = box5498_6_gram8_right := by decide +kernel

private def box5498_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram8_left.bind (run row5498Orientation.signs 7 0x5362645242856582816280628652))).map Grid.toRows)
private def box5498_6_gram9_run0 : Option (Grid 12) := box5498_6_gram9_run0Rows.map Grid.ofRows
private theorem box5498_6_gram9_run0_eq : (box5498_6_gram8_left.bind (run row5498Orientation.signs 7 0x5362645242856582816280628652)) = box5498_6_gram9_run0 := by decide +kernel

private theorem box5498_6_gram9_run : box5498_6_gram8_left.bind (run row5498Orientation.signs 7 0x5362645242856582816280628652) = box5498_6_gram9_run0 :=
  box5498_6_gram9_run0_eq

private def box5498_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram9_run0 0 0 3 8 (43352836386111) false).map Grid.toRows)
private def box5498_6_gram9_left : Option (Grid 12) := box5498_6_gram9_leftRows.map Grid.ofRows
private theorem box5498_6_gram9_left_eq : splitChild? row5498Orientation.signs box5498_6_gram9_run0 0 0 3 8 (43352836386111) false = box5498_6_gram9_left := by decide +kernel

private def box5498_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram9_run0 0 0 3 8 (43352836386111) true).map Grid.toRows)
private def box5498_6_gram9_right : Option (Grid 12) := box5498_6_gram9_rightRows.map Grid.ofRows
private theorem box5498_6_gram9_right_eq : splitChild? row5498Orientation.signs box5498_6_gram9_run0 0 0 3 8 (43352836386111) true = box5498_6_gram9_right := by decide +kernel

private def box5498_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram9_left.bind (run row5498Orientation.signs 8 0x65b8b5648632645165218630512064b8b4975087758374835183708380735382813280324381))).map Grid.toRows)
private def box5498_6_gram10_run0 : Option (Grid 12) := box5498_6_gram10_run0Rows.map Grid.ofRows
private theorem box5498_6_gram10_run0_eq : (box5498_6_gram9_left.bind (run row5498Orientation.signs 8 0x65b8b5648632645165218630512064b8b4975087758374835183708380735382813280324381)) = box5498_6_gram10_run0 := by decide +kernel

private def box5498_6_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram10_run0.bind (run row5498Orientation.signs 8 0x65b8b5648632645165218630512064b8b49750877583))).map Grid.toRows)
private def box5498_6_gram10_run8 : Option (Grid 12) := box5498_6_gram10_run8Rows.map Grid.ofRows
private theorem box5498_6_gram10_run8_eq : (box5498_6_gram10_run0.bind (run row5498Orientation.signs 8 0x65b8b5648632645165218630512064b8b49750877583)) = box5498_6_gram10_run8 := by decide +kernel

private def box5498_6_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram10_run8.bind (run row5498Orientation.signs 3 0x65b8b5648632))).map Grid.toRows)
private def box5498_6_gram10_run16 : Option (Grid 12) := box5498_6_gram10_run16Rows.map Grid.ofRows
private theorem box5498_6_gram10_run16_eq : (box5498_6_gram10_run8.bind (run row5498Orientation.signs 3 0x65b8b5648632)) = box5498_6_gram10_run16 := by decide +kernel

private theorem box5498_6_gram10_run : box5498_6_gram9_left.bind (run row5498Orientation.signs 19 0x65b8b5648632645165218630512064b8b4975087758374835183708380735382813280324381) = box5498_6_gram10_run16 :=
  run_from_eq row5498Orientation.signs 8 11 0x65b8b5648632645165218630512064b8b4975087758374835183708380735382813280324381 box5498_6_gram10_run0_eq (run_from_eq row5498Orientation.signs 8 3 0x65b8b5648632645165218630512064b8b49750877583 box5498_6_gram10_run8_eq (box5498_6_gram10_run16_eq))

def box5498_6_gram10 : Tree 12 := .close 19 0x65b8b5648632645165218630512064b8b4975087758374835183708380735382813280324381
private theorem box5498_6_gram10_checked : box5498_6_gram10.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box5498_6_gram10_run (by decide +kernel)

private def box5498_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram9_right.bind (run row5498Orientation.signs 4 0x8532538775835382))).map Grid.toRows)
private def box5498_6_gram11_run0 : Option (Grid 12) := box5498_6_gram11_run0Rows.map Grid.ofRows
private theorem box5498_6_gram11_run0_eq : (box5498_6_gram9_right.bind (run row5498Orientation.signs 4 0x8532538775835382)) = box5498_6_gram11_run0 := by decide +kernel

private theorem box5498_6_gram11_run : box5498_6_gram9_right.bind (run row5498Orientation.signs 4 0x8532538775835382) = box5498_6_gram11_run0 :=
  box5498_6_gram11_run0_eq

def box5498_6_gram11 : Tree 12 := .close 4 0x8532538775835382
private theorem box5498_6_gram11_checked : box5498_6_gram11.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box5498_6_gram11_run (by decide +kernel)

def box5498_6_gram9 : Tree 12 := .split 7 0x5362645242856582816280628652 3 8 (43352836386111) box5498_6_gram10 box5498_6_gram11
private theorem box5498_6_gram9_checked : box5498_6_gram9.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box5498_6_gram9_run box5498_6_gram9_left_eq box5498_6_gram9_right_eq box5498_6_gram10_checked box5498_6_gram11_checked

private def box5498_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram8_right.bind (run row5498Orientation.signs 3 0x536265828062))).map Grid.toRows)
private def box5498_6_gram12_run0 : Option (Grid 12) := box5498_6_gram12_run0Rows.map Grid.ofRows
private theorem box5498_6_gram12_run0_eq : (box5498_6_gram8_right.bind (run row5498Orientation.signs 3 0x536265828062)) = box5498_6_gram12_run0 := by decide +kernel

private theorem box5498_6_gram12_run : box5498_6_gram8_right.bind (run row5498Orientation.signs 3 0x536265828062) = box5498_6_gram12_run0 :=
  box5498_6_gram12_run0_eq

private def box5498_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram12_run0 0 0 3 8 (43352836386111) false).map Grid.toRows)
private def box5498_6_gram12_left : Option (Grid 12) := box5498_6_gram12_leftRows.map Grid.ofRows
private theorem box5498_6_gram12_left_eq : splitChild? row5498Orientation.signs box5498_6_gram12_run0 0 0 3 8 (43352836386111) false = box5498_6_gram12_left := by decide +kernel

private def box5498_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram12_run0 0 0 3 8 (43352836386111) true).map Grid.toRows)
private def box5498_6_gram12_right : Option (Grid 12) := box5498_6_gram12_rightRows.map Grid.ofRows
private theorem box5498_6_gram12_right_eq : splitChild? row5498Orientation.signs box5498_6_gram12_run0 0 0 3 8 (43352836386111) true = box5498_6_gram12_right := by decide +kernel

private def box5498_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram12_left.bind (run row5498Orientation.signs 2 0x83208073))).map Grid.toRows)
private def box5498_6_gram13_run0 : Option (Grid 12) := box5498_6_gram13_run0Rows.map Grid.ofRows
private theorem box5498_6_gram13_run0_eq : (box5498_6_gram12_left.bind (run row5498Orientation.signs 2 0x83208073)) = box5498_6_gram13_run0 := by decide +kernel

private theorem box5498_6_gram13_run : box5498_6_gram12_left.bind (run row5498Orientation.signs 2 0x83208073) = box5498_6_gram13_run0 :=
  box5498_6_gram13_run0_eq

def box5498_6_gram13 : Tree 12 := .close 2 0x83208073
private theorem box5498_6_gram13_checked : box5498_6_gram13.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box5498_6_gram13_run (by decide +kernel)

private def box5498_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram12_right.bind (run row5498Orientation.signs 4 0x8532538775835382))).map Grid.toRows)
private def box5498_6_gram14_run0 : Option (Grid 12) := box5498_6_gram14_run0Rows.map Grid.ofRows
private theorem box5498_6_gram14_run0_eq : (box5498_6_gram12_right.bind (run row5498Orientation.signs 4 0x8532538775835382)) = box5498_6_gram14_run0 := by decide +kernel

private theorem box5498_6_gram14_run : box5498_6_gram12_right.bind (run row5498Orientation.signs 4 0x8532538775835382) = box5498_6_gram14_run0 :=
  box5498_6_gram14_run0_eq

def box5498_6_gram14 : Tree 12 := .close 4 0x8532538775835382
private theorem box5498_6_gram14_checked : box5498_6_gram14.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box5498_6_gram14_run (by decide +kernel)

def box5498_6_gram12 : Tree 12 := .split 3 0x536265828062 3 8 (43352836386111) box5498_6_gram13 box5498_6_gram14
private theorem box5498_6_gram12_checked : box5498_6_gram12.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box5498_6_gram12_run box5498_6_gram12_left_eq box5498_6_gram12_right_eq box5498_6_gram13_checked box5498_6_gram14_checked

def box5498_6_gram8 : Tree 12 := .split 4 0x3210213032102130 2 8 (-183085206186910) box5498_6_gram9 box5498_6_gram12
private theorem box5498_6_gram8_checked : box5498_6_gram8.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box5498_6_gram8_run box5498_6_gram8_left_eq box5498_6_gram8_right_eq box5498_6_gram9_checked box5498_6_gram12_checked

def box5498_6_gram4 : Tree 12 := .split 1 0x5387 2 3 (81195570124292) box5498_6_gram5 box5498_6_gram8
private theorem box5498_6_gram4_checked : box5498_6_gram4.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box5498_6_gram4_run box5498_6_gram4_left_eq box5498_6_gram4_right_eq box5498_6_gram5_checked box5498_6_gram8_checked

private theorem box5498_6_gram15_run : box5498_6_gram3_right.bind (run row5498Orientation.signs 0 0x0) = box5498_6_gram3_right :=
  run_from_zero row5498Orientation.signs 0 box5498_6_gram3_right

private def box5498_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram3_right 0 0 2 3 (81195570124292) false).map Grid.toRows)
private def box5498_6_gram15_left : Option (Grid 12) := box5498_6_gram15_leftRows.map Grid.ofRows
private theorem box5498_6_gram15_left_eq : splitChild? row5498Orientation.signs box5498_6_gram3_right 0 0 2 3 (81195570124292) false = box5498_6_gram15_left := by decide +kernel

private def box5498_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram3_right 0 0 2 3 (81195570124292) true).map Grid.toRows)
private def box5498_6_gram15_right : Option (Grid 12) := box5498_6_gram15_rightRows.map Grid.ofRows
private theorem box5498_6_gram15_right_eq : splitChild? row5498Orientation.signs box5498_6_gram3_right 0 0 2 3 (81195570124292) true = box5498_6_gram15_right := by decide +kernel

private def box5498_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram15_left.bind (run row5498Orientation.signs 2 0x32612130))).map Grid.toRows)
private def box5498_6_gram16_run0 : Option (Grid 12) := box5498_6_gram16_run0Rows.map Grid.ofRows
private theorem box5498_6_gram16_run0_eq : (box5498_6_gram15_left.bind (run row5498Orientation.signs 2 0x32612130)) = box5498_6_gram16_run0 := by decide +kernel

private theorem box5498_6_gram16_run : box5498_6_gram15_left.bind (run row5498Orientation.signs 2 0x32612130) = box5498_6_gram16_run0 :=
  box5498_6_gram16_run0_eq

private def box5498_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram16_run0 0 0 2 8 (-183085206186910) false).map Grid.toRows)
private def box5498_6_gram16_left : Option (Grid 12) := box5498_6_gram16_leftRows.map Grid.ofRows
private theorem box5498_6_gram16_left_eq : splitChild? row5498Orientation.signs box5498_6_gram16_run0 0 0 2 8 (-183085206186910) false = box5498_6_gram16_left := by decide +kernel

private def box5498_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram16_run0 0 0 2 8 (-183085206186910) true).map Grid.toRows)
private def box5498_6_gram16_right : Option (Grid 12) := box5498_6_gram16_rightRows.map Grid.ofRows
private theorem box5498_6_gram16_right_eq : splitChild? row5498Orientation.signs box5498_6_gram16_run0 0 0 2 8 (-183085206186910) true = box5498_6_gram16_right := by decide +kernel

private def box5498_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram16_left.bind (run row5498Orientation.signs 8 0x75b8b582b285b582b285b582b285b582b285b582b285b5825362b28565828652))).map Grid.toRows)
private def box5498_6_gram17_run0 : Option (Grid 12) := box5498_6_gram17_run0Rows.map Grid.ofRows
private theorem box5498_6_gram17_run0_eq : (box5498_6_gram16_left.bind (run row5498Orientation.signs 8 0x75b8b582b285b582b285b582b285b582b285b582b285b5825362b28565828652)) = box5498_6_gram17_run0 := by decide +kernel

private def box5498_6_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram17_run0.bind (run row5498Orientation.signs 8 0x75b8b582b285b582b285b582b285b582))).map Grid.toRows)
private def box5498_6_gram17_run8 : Option (Grid 12) := box5498_6_gram17_run8Rows.map Grid.ofRows
private theorem box5498_6_gram17_run8_eq : (box5498_6_gram17_run0.bind (run row5498Orientation.signs 8 0x75b8b582b285b582b285b582b285b582)) = box5498_6_gram17_run8 := by decide +kernel

private theorem box5498_6_gram17_run : box5498_6_gram16_left.bind (run row5498Orientation.signs 16 0x75b8b582b285b582b285b582b285b582b285b582b285b5825362b28565828652) = box5498_6_gram17_run8 :=
  run_from_eq row5498Orientation.signs 8 8 0x75b8b582b285b582b285b582b285b582b285b582b285b5825362b28565828652 box5498_6_gram17_run0_eq (box5498_6_gram17_run8_eq)

private def box5498_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram17_run8 0 0 3 8 (89930292986377) false).map Grid.toRows)
private def box5498_6_gram17_left : Option (Grid 12) := box5498_6_gram17_leftRows.map Grid.ofRows
private theorem box5498_6_gram17_left_eq : splitChild? row5498Orientation.signs box5498_6_gram17_run8 0 0 3 8 (89930292986377) false = box5498_6_gram17_left := by decide +kernel

private def box5498_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram17_run8 0 0 3 8 (89930292986377) true).map Grid.toRows)
private def box5498_6_gram17_right : Option (Grid 12) := box5498_6_gram17_rightRows.map Grid.ofRows
private theorem box5498_6_gram17_right_eq : splitChild? row5498Orientation.signs box5498_6_gram17_run8 0 0 3 8 (89930292986377) true = box5498_6_gram17_right := by decide +kernel

private def box5498_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram17_left.bind (run row5498Orientation.signs 3 0x853253875382))).map Grid.toRows)
private def box5498_6_gram18_run0 : Option (Grid 12) := box5498_6_gram18_run0Rows.map Grid.ofRows
private theorem box5498_6_gram18_run0_eq : (box5498_6_gram17_left.bind (run row5498Orientation.signs 3 0x853253875382)) = box5498_6_gram18_run0 := by decide +kernel

private theorem box5498_6_gram18_run : box5498_6_gram17_left.bind (run row5498Orientation.signs 3 0x853253875382) = box5498_6_gram18_run0 :=
  box5498_6_gram18_run0_eq

def box5498_6_gram18 : Tree 12 := .close 3 0x853253875382
private theorem box5498_6_gram18_checked : box5498_6_gram18.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box5498_6_gram18_run (by decide +kernel)

private def box5498_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram17_right.bind (run row5498Orientation.signs 4 0x5362538765828632))).map Grid.toRows)
private def box5498_6_gram19_run0 : Option (Grid 12) := box5498_6_gram19_run0Rows.map Grid.ofRows
private theorem box5498_6_gram19_run0_eq : (box5498_6_gram17_right.bind (run row5498Orientation.signs 4 0x5362538765828632)) = box5498_6_gram19_run0 := by decide +kernel

private theorem box5498_6_gram19_run : box5498_6_gram17_right.bind (run row5498Orientation.signs 4 0x5362538765828632) = box5498_6_gram19_run0 :=
  box5498_6_gram19_run0_eq

private def box5498_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram19_run0 0 0 2 3 (65570898132207) false).map Grid.toRows)
private def box5498_6_gram19_left : Option (Grid 12) := box5498_6_gram19_leftRows.map Grid.ofRows
private theorem box5498_6_gram19_left_eq : splitChild? row5498Orientation.signs box5498_6_gram19_run0 0 0 2 3 (65570898132207) false = box5498_6_gram19_left := by decide +kernel

private def box5498_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram19_run0 0 0 2 3 (65570898132207) true).map Grid.toRows)
private def box5498_6_gram19_right : Option (Grid 12) := box5498_6_gram19_rightRows.map Grid.ofRows
private theorem box5498_6_gram19_right_eq : splitChild? row5498Orientation.signs box5498_6_gram19_run0 0 0 2 3 (65570898132207) true = box5498_6_gram19_right := by decide +kernel

private def box5498_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram19_left.bind (run row5498Orientation.signs 2 0x32855382))).map Grid.toRows)
private def box5498_6_gram20_run0 : Option (Grid 12) := box5498_6_gram20_run0Rows.map Grid.ofRows
private theorem box5498_6_gram20_run0_eq : (box5498_6_gram19_left.bind (run row5498Orientation.signs 2 0x32855382)) = box5498_6_gram20_run0 := by decide +kernel

private theorem box5498_6_gram20_run : box5498_6_gram19_left.bind (run row5498Orientation.signs 2 0x32855382) = box5498_6_gram20_run0 :=
  box5498_6_gram20_run0_eq

def box5498_6_gram20 : Tree 12 := .close 2 0x32855382
private theorem box5498_6_gram20_checked : box5498_6_gram20.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box5498_6_gram20_run (by decide +kernel)

private def box5498_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram19_right.bind (run row5498Orientation.signs 8 0x53215130532051205387516350635362506265327560512050635382536250626532613260322130))).map Grid.toRows)
private def box5498_6_gram21_run0 : Option (Grid 12) := box5498_6_gram21_run0Rows.map Grid.ofRows
private theorem box5498_6_gram21_run0_eq : (box5498_6_gram19_right.bind (run row5498Orientation.signs 8 0x53215130532051205387516350635362506265327560512050635382536250626532613260322130)) = box5498_6_gram21_run0 := by decide +kernel

private def box5498_6_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram21_run0.bind (run row5498Orientation.signs 8 0x532151305320512053875163506353625062653275605120))).map Grid.toRows)
private def box5498_6_gram21_run8 : Option (Grid 12) := box5498_6_gram21_run8Rows.map Grid.ofRows
private theorem box5498_6_gram21_run8_eq : (box5498_6_gram21_run0.bind (run row5498Orientation.signs 8 0x532151305320512053875163506353625062653275605120)) = box5498_6_gram21_run8 := by decide +kernel

private def box5498_6_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram21_run8.bind (run row5498Orientation.signs 4 0x5321513053205120))).map Grid.toRows)
private def box5498_6_gram21_run16 : Option (Grid 12) := box5498_6_gram21_run16Rows.map Grid.ofRows
private theorem box5498_6_gram21_run16_eq : (box5498_6_gram21_run8.bind (run row5498Orientation.signs 4 0x5321513053205120)) = box5498_6_gram21_run16 := by decide +kernel

private theorem box5498_6_gram21_run : box5498_6_gram19_right.bind (run row5498Orientation.signs 20 0x53215130532051205387516350635362506265327560512050635382536250626532613260322130) = box5498_6_gram21_run16 :=
  run_from_eq row5498Orientation.signs 8 12 0x53215130532051205387516350635362506265327560512050635382536250626532613260322130 box5498_6_gram21_run0_eq (run_from_eq row5498Orientation.signs 8 4 0x532151305320512053875163506353625062653275605120 box5498_6_gram21_run8_eq (box5498_6_gram21_run16_eq))

def box5498_6_gram21 : Tree 12 := .close 20 0x53215130532051205387516350635362506265327560512050635382536250626532613260322130
private theorem box5498_6_gram21_checked : box5498_6_gram21.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram19_right = true :=
  Tree.checkToFrom_close_eq box5498_6_gram21_run (by decide +kernel)

def box5498_6_gram19 : Tree 12 := .split 4 0x5362538765828632 2 3 (65570898132207) box5498_6_gram20 box5498_6_gram21
private theorem box5498_6_gram19_checked : box5498_6_gram19.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram17_right = true :=
  Tree.checkToFrom_split_eq box5498_6_gram19_run box5498_6_gram19_left_eq box5498_6_gram19_right_eq box5498_6_gram20_checked box5498_6_gram21_checked

def box5498_6_gram17 : Tree 12 := .split 16 0x75b8b582b285b582b285b582b285b582b285b582b285b5825362b28565828652 3 8 (89930292986377) box5498_6_gram18 box5498_6_gram19
private theorem box5498_6_gram17_checked : box5498_6_gram17.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box5498_6_gram17_run box5498_6_gram17_left_eq box5498_6_gram17_right_eq box5498_6_gram18_checked box5498_6_gram19_checked

private def box5498_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram16_right.bind (run row5498Orientation.signs 8 0x85323285835253875382536275b8b58265828632))).map Grid.toRows)
private def box5498_6_gram22_run0 : Option (Grid 12) := box5498_6_gram22_run0Rows.map Grid.ofRows
private theorem box5498_6_gram22_run0_eq : (box5498_6_gram16_right.bind (run row5498Orientation.signs 8 0x85323285835253875382536275b8b58265828632)) = box5498_6_gram22_run0 := by decide +kernel

private def box5498_6_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram22_run0.bind (run row5498Orientation.signs 2 0x85323285))).map Grid.toRows)
private def box5498_6_gram22_run8 : Option (Grid 12) := box5498_6_gram22_run8Rows.map Grid.ofRows
private theorem box5498_6_gram22_run8_eq : (box5498_6_gram22_run0.bind (run row5498Orientation.signs 2 0x85323285)) = box5498_6_gram22_run8 := by decide +kernel

private theorem box5498_6_gram22_run : box5498_6_gram16_right.bind (run row5498Orientation.signs 10 0x85323285835253875382536275b8b58265828632) = box5498_6_gram22_run8 :=
  run_from_eq row5498Orientation.signs 8 2 0x85323285835253875382536275b8b58265828632 box5498_6_gram22_run0_eq (box5498_6_gram22_run8_eq)

def box5498_6_gram22 : Tree 12 := .close 10 0x85323285835253875382536275b8b58265828632
private theorem box5498_6_gram22_checked : box5498_6_gram22.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box5498_6_gram22_run (by decide +kernel)

def box5498_6_gram16 : Tree 12 := .split 2 0x32612130 2 8 (-183085206186910) box5498_6_gram17 box5498_6_gram22
private theorem box5498_6_gram16_checked : box5498_6_gram16.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram15_left = true :=
  Tree.checkToFrom_split_eq box5498_6_gram16_run box5498_6_gram16_left_eq box5498_6_gram16_right_eq box5498_6_gram17_checked box5498_6_gram22_checked

private def box5498_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram15_right.bind (run row5498Orientation.signs 8 0x60322130321021303210213032102130321021303210))).map Grid.toRows)
private def box5498_6_gram23_run0 : Option (Grid 12) := box5498_6_gram23_run0Rows.map Grid.ofRows
private theorem box5498_6_gram23_run0_eq : (box5498_6_gram15_right.bind (run row5498Orientation.signs 8 0x60322130321021303210213032102130321021303210)) = box5498_6_gram23_run0 := by decide +kernel

private def box5498_6_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram23_run0.bind (run row5498Orientation.signs 3 0x603221303210))).map Grid.toRows)
private def box5498_6_gram23_run8 : Option (Grid 12) := box5498_6_gram23_run8Rows.map Grid.ofRows
private theorem box5498_6_gram23_run8_eq : (box5498_6_gram23_run0.bind (run row5498Orientation.signs 3 0x603221303210)) = box5498_6_gram23_run8 := by decide +kernel

private theorem box5498_6_gram23_run : box5498_6_gram15_right.bind (run row5498Orientation.signs 11 0x60322130321021303210213032102130321021303210) = box5498_6_gram23_run8 :=
  run_from_eq row5498Orientation.signs 8 3 0x60322130321021303210213032102130321021303210 box5498_6_gram23_run0_eq (box5498_6_gram23_run8_eq)

private def box5498_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram23_run8 0 0 2 8 (-183085206186910) false).map Grid.toRows)
private def box5498_6_gram23_left : Option (Grid 12) := box5498_6_gram23_leftRows.map Grid.ofRows
private theorem box5498_6_gram23_left_eq : splitChild? row5498Orientation.signs box5498_6_gram23_run8 0 0 2 8 (-183085206186910) false = box5498_6_gram23_left := by decide +kernel

private def box5498_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram23_run8 0 0 2 8 (-183085206186910) true).map Grid.toRows)
private def box5498_6_gram23_right : Option (Grid 12) := box5498_6_gram23_rightRows.map Grid.ofRows
private theorem box5498_6_gram23_right_eq : splitChild? row5498Orientation.signs box5498_6_gram23_run8 0 0 2 8 (-183085206186910) true = box5498_6_gram23_right := by decide +kernel

private def box5498_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram23_left.bind (run row5498Orientation.signs 8 0xb285b5825362b0625062b285b5826582816286528632))).map Grid.toRows)
private def box5498_6_gram24_run0 : Option (Grid 12) := box5498_6_gram24_run0Rows.map Grid.ofRows
private theorem box5498_6_gram24_run0_eq : (box5498_6_gram23_left.bind (run row5498Orientation.signs 8 0xb285b5825362b0625062b285b5826582816286528632)) = box5498_6_gram24_run0 := by decide +kernel

private def box5498_6_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram24_run0.bind (run row5498Orientation.signs 3 0xb285b5825362))).map Grid.toRows)
private def box5498_6_gram24_run8 : Option (Grid 12) := box5498_6_gram24_run8Rows.map Grid.ofRows
private theorem box5498_6_gram24_run8_eq : (box5498_6_gram24_run0.bind (run row5498Orientation.signs 3 0xb285b5825362)) = box5498_6_gram24_run8 := by decide +kernel

private theorem box5498_6_gram24_run : box5498_6_gram23_left.bind (run row5498Orientation.signs 11 0xb285b5825362b0625062b285b5826582816286528632) = box5498_6_gram24_run8 :=
  run_from_eq row5498Orientation.signs 8 3 0xb285b5825362b0625062b285b5826582816286528632 box5498_6_gram24_run0_eq (box5498_6_gram24_run8_eq)

private def box5498_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram24_run8 0 0 3 8 (89930292986377) false).map Grid.toRows)
private def box5498_6_gram24_left : Option (Grid 12) := box5498_6_gram24_leftRows.map Grid.ofRows
private theorem box5498_6_gram24_left_eq : splitChild? row5498Orientation.signs box5498_6_gram24_run8 0 0 3 8 (89930292986377) false = box5498_6_gram24_left := by decide +kernel

private def box5498_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram24_run8 0 0 3 8 (89930292986377) true).map Grid.toRows)
private def box5498_6_gram24_right : Option (Grid 12) := box5498_6_gram24_rightRows.map Grid.ofRows
private theorem box5498_6_gram24_right_eq : splitChild? row5498Orientation.signs box5498_6_gram24_run8 0 0 3 8 (89930292986377) true = box5498_6_gram24_right := by decide +kernel

private def box5498_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram24_left.bind (run row5498Orientation.signs 8 0x4261642164b842b8b4655483645342535382536265326431432164b842b85387b470754040317483428343818132))).map Grid.toRows)
private def box5498_6_gram25_run0 : Option (Grid 12) := box5498_6_gram25_run0Rows.map Grid.ofRows
private theorem box5498_6_gram25_run0_eq : (box5498_6_gram24_left.bind (run row5498Orientation.signs 8 0x4261642164b842b8b4655483645342535382536265326431432164b842b85387b470754040317483428343818132)) = box5498_6_gram25_run0 := by decide +kernel

private def box5498_6_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram25_run0.bind (run row5498Orientation.signs 8 0x4261642164b842b8b4655483645342535382536265326431432164b842b8))).map Grid.toRows)
private def box5498_6_gram25_run8 : Option (Grid 12) := box5498_6_gram25_run8Rows.map Grid.ofRows
private theorem box5498_6_gram25_run8_eq : (box5498_6_gram25_run0.bind (run row5498Orientation.signs 8 0x4261642164b842b8b4655483645342535382536265326431432164b842b8)) = box5498_6_gram25_run8 := by decide +kernel

private def box5498_6_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram25_run8.bind (run row5498Orientation.signs 7 0x4261642164b842b8b46554836453))).map Grid.toRows)
private def box5498_6_gram25_run16 : Option (Grid 12) := box5498_6_gram25_run16Rows.map Grid.ofRows
private theorem box5498_6_gram25_run16_eq : (box5498_6_gram25_run8.bind (run row5498Orientation.signs 7 0x4261642164b842b8b46554836453)) = box5498_6_gram25_run16 := by decide +kernel

private theorem box5498_6_gram25_run : box5498_6_gram24_left.bind (run row5498Orientation.signs 23 0x4261642164b842b8b4655483645342535382536265326431432164b842b85387b470754040317483428343818132) = box5498_6_gram25_run16 :=
  run_from_eq row5498Orientation.signs 8 15 0x4261642164b842b8b4655483645342535382536265326431432164b842b85387b470754040317483428343818132 box5498_6_gram25_run0_eq (run_from_eq row5498Orientation.signs 8 7 0x4261642164b842b8b4655483645342535382536265326431432164b842b8 box5498_6_gram25_run8_eq (box5498_6_gram25_run16_eq))

def box5498_6_gram25 : Tree 12 := .close 23 0x4261642164b842b8b4655483645342535382536265326431432164b842b85387b470754040317483428343818132
private theorem box5498_6_gram25_checked : box5498_6_gram25.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram24_left = true :=
  Tree.checkToFrom_close_eq box5498_6_gram25_run (by decide +kernel)

private def box5498_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram24_right.bind (run row5498Orientation.signs 8 0xb184b45381525132435153205120b36550636532538775b0b582b162b062b283))).map Grid.toRows)
private def box5498_6_gram26_run0 : Option (Grid 12) := box5498_6_gram26_run0Rows.map Grid.ofRows
private theorem box5498_6_gram26_run0_eq : (box5498_6_gram24_right.bind (run row5498Orientation.signs 8 0xb184b45381525132435153205120b36550636532538775b0b582b162b062b283)) = box5498_6_gram26_run0 := by decide +kernel

private def box5498_6_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram26_run0.bind (run row5498Orientation.signs 8 0xb184b45381525132435153205120b365))).map Grid.toRows)
private def box5498_6_gram26_run8 : Option (Grid 12) := box5498_6_gram26_run8Rows.map Grid.ofRows
private theorem box5498_6_gram26_run8_eq : (box5498_6_gram26_run0.bind (run row5498Orientation.signs 8 0xb184b45381525132435153205120b365)) = box5498_6_gram26_run8 := by decide +kernel

private theorem box5498_6_gram26_run : box5498_6_gram24_right.bind (run row5498Orientation.signs 16 0xb184b45381525132435153205120b36550636532538775b0b582b162b062b283) = box5498_6_gram26_run8 :=
  run_from_eq row5498Orientation.signs 8 8 0xb184b45381525132435153205120b36550636532538775b0b582b162b062b283 box5498_6_gram26_run0_eq (box5498_6_gram26_run8_eq)

def box5498_6_gram26 : Tree 12 := .close 16 0xb184b45381525132435153205120b36550636532538775b0b582b162b062b283
private theorem box5498_6_gram26_checked : box5498_6_gram26.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram24_right = true :=
  Tree.checkToFrom_close_eq box5498_6_gram26_run (by decide +kernel)

def box5498_6_gram24 : Tree 12 := .split 11 0xb285b5825362b0625062b285b5826582816286528632 3 8 (89930292986377) box5498_6_gram25 box5498_6_gram26
private theorem box5498_6_gram24_checked : box5498_6_gram24.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram23_left = true :=
  Tree.checkToFrom_split_eq box5498_6_gram24_run box5498_6_gram24_left_eq box5498_6_gram24_right_eq box5498_6_gram25_checked box5498_6_gram26_checked

private def box5498_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram23_right.bind (run row5498Orientation.signs 8 0x321021b63285b184b274725475837483b4534253754353828352534254324321423042b853877285748340314321b47075404230421074834031432142b8b4704210b0624031b2857483b5824381b285536250628132b582658281628632))).map Grid.toRows)
private def box5498_6_gram27_run0 : Option (Grid 12) := box5498_6_gram27_run0Rows.map Grid.ofRows
private theorem box5498_6_gram27_run0_eq : (box5498_6_gram23_right.bind (run row5498Orientation.signs 8 0x321021b63285b184b274725475837483b4534253754353828352534254324321423042b853877285748340314321b47075404230421074834031432142b8b4704210b0624031b2857483b5824381b285536250628132b582658281628632)) = box5498_6_gram27_run0 := by decide +kernel

private def box5498_6_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram27_run0.bind (run row5498Orientation.signs 8 0x321021b63285b184b274725475837483b4534253754353828352534254324321423042b853877285748340314321b47075404230421074834031432142b8b4704210b0624031b2857483b5824381))).map Grid.toRows)
private def box5498_6_gram27_run8 : Option (Grid 12) := box5498_6_gram27_run8Rows.map Grid.ofRows
private theorem box5498_6_gram27_run8_eq : (box5498_6_gram27_run0.bind (run row5498Orientation.signs 8 0x321021b63285b184b274725475837483b4534253754353828352534254324321423042b853877285748340314321b47075404230421074834031432142b8b4704210b0624031b2857483b5824381)) = box5498_6_gram27_run8 := by decide +kernel

private def box5498_6_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram27_run8.bind (run row5498Orientation.signs 8 0x321021b63285b184b274725475837483b4534253754353828352534254324321423042b853877285748340314321b47075404230421074834031432142b8))).map Grid.toRows)
private def box5498_6_gram27_run16 : Option (Grid 12) := box5498_6_gram27_run16Rows.map Grid.ofRows
private theorem box5498_6_gram27_run16_eq : (box5498_6_gram27_run8.bind (run row5498Orientation.signs 8 0x321021b63285b184b274725475837483b4534253754353828352534254324321423042b853877285748340314321b47075404230421074834031432142b8)) = box5498_6_gram27_run16 := by decide +kernel

private def box5498_6_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram27_run16.bind (run row5498Orientation.signs 8 0x321021b63285b184b274725475837483b4534253754353828352534254324321423042b853877285748340314321))).map Grid.toRows)
private def box5498_6_gram27_run24 : Option (Grid 12) := box5498_6_gram27_run24Rows.map Grid.ofRows
private theorem box5498_6_gram27_run24_eq : (box5498_6_gram27_run16.bind (run row5498Orientation.signs 8 0x321021b63285b184b274725475837483b4534253754353828352534254324321423042b853877285748340314321)) = box5498_6_gram27_run24 := by decide +kernel

private def box5498_6_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram27_run24.bind (run row5498Orientation.signs 8 0x321021b63285b184b274725475837483b453425375435382835253425432))).map Grid.toRows)
private def box5498_6_gram27_run32 : Option (Grid 12) := box5498_6_gram27_run32Rows.map Grid.ofRows
private theorem box5498_6_gram27_run32_eq : (box5498_6_gram27_run24.bind (run row5498Orientation.signs 8 0x321021b63285b184b274725475837483b453425375435382835253425432)) = box5498_6_gram27_run32 := by decide +kernel

private def box5498_6_gram27_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram27_run32.bind (run row5498Orientation.signs 7 0x321021b63285b184b27472547583))).map Grid.toRows)
private def box5498_6_gram27_run40 : Option (Grid 12) := box5498_6_gram27_run40Rows.map Grid.ofRows
private theorem box5498_6_gram27_run40_eq : (box5498_6_gram27_run32.bind (run row5498Orientation.signs 7 0x321021b63285b184b27472547583)) = box5498_6_gram27_run40 := by decide +kernel

private theorem box5498_6_gram27_run : box5498_6_gram23_right.bind (run row5498Orientation.signs 47 0x321021b63285b184b274725475837483b4534253754353828352534254324321423042b853877285748340314321b47075404230421074834031432142b8b4704210b0624031b2857483b5824381b285536250628132b582658281628632) = box5498_6_gram27_run40 :=
  run_from_eq row5498Orientation.signs 8 39 0x321021b63285b184b274725475837483b4534253754353828352534254324321423042b853877285748340314321b47075404230421074834031432142b8b4704210b0624031b2857483b5824381b285536250628132b582658281628632 box5498_6_gram27_run0_eq (run_from_eq row5498Orientation.signs 8 31 0x321021b63285b184b274725475837483b4534253754353828352534254324321423042b853877285748340314321b47075404230421074834031432142b8b4704210b0624031b2857483b5824381 box5498_6_gram27_run8_eq (run_from_eq row5498Orientation.signs 8 23 0x321021b63285b184b274725475837483b4534253754353828352534254324321423042b853877285748340314321b47075404230421074834031432142b8 box5498_6_gram27_run16_eq (run_from_eq row5498Orientation.signs 8 15 0x321021b63285b184b274725475837483b4534253754353828352534254324321423042b853877285748340314321 box5498_6_gram27_run24_eq (run_from_eq row5498Orientation.signs 8 7 0x321021b63285b184b274725475837483b453425375435382835253425432 box5498_6_gram27_run32_eq (box5498_6_gram27_run40_eq)))))

def box5498_6_gram27 : Tree 12 := .close 47 0x321021b63285b184b274725475837483b4534253754353828352534254324321423042b853877285748340314321b47075404230421074834031432142b8b4704210b0624031b2857483b5824381b285536250628132b582658281628632
private theorem box5498_6_gram27_checked : box5498_6_gram27.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram23_right = true :=
  Tree.checkToFrom_close_eq box5498_6_gram27_run (by decide +kernel)

def box5498_6_gram23 : Tree 12 := .split 11 0x60322130321021303210213032102130321021303210 2 8 (-183085206186910) box5498_6_gram24 box5498_6_gram27
private theorem box5498_6_gram23_checked : box5498_6_gram23.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram15_right = true :=
  Tree.checkToFrom_split_eq box5498_6_gram23_run box5498_6_gram23_left_eq box5498_6_gram23_right_eq box5498_6_gram24_checked box5498_6_gram27_checked

def box5498_6_gram15 : Tree 12 := .split 0 0x0 2 3 (81195570124292) box5498_6_gram16 box5498_6_gram23
private theorem box5498_6_gram15_checked : box5498_6_gram15.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box5498_6_gram15_run box5498_6_gram15_left_eq box5498_6_gram15_right_eq box5498_6_gram16_checked box5498_6_gram23_checked

def box5498_6_gram3 : Tree 12 := .split 3 0xb28565828652 3 8 (66641564686244) box5498_6_gram4 box5498_6_gram15
private theorem box5498_6_gram3_checked : box5498_6_gram3.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box5498_6_gram3_run box5498_6_gram3_left_eq box5498_6_gram3_right_eq box5498_6_gram4_checked box5498_6_gram15_checked

private def box5498_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram2_right.bind (run row5498Orientation.signs 1 0x6582))).map Grid.toRows)
private def box5498_6_gram28_run0 : Option (Grid 12) := box5498_6_gram28_run0Rows.map Grid.ofRows
private theorem box5498_6_gram28_run0_eq : (box5498_6_gram2_right.bind (run row5498Orientation.signs 1 0x6582)) = box5498_6_gram28_run0 := by decide +kernel

private theorem box5498_6_gram28_run : box5498_6_gram2_right.bind (run row5498Orientation.signs 1 0x6582) = box5498_6_gram28_run0 :=
  box5498_6_gram28_run0_eq

private def box5498_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram28_run0 0 0 3 8 (66641564686244) false).map Grid.toRows)
private def box5498_6_gram28_left : Option (Grid 12) := box5498_6_gram28_leftRows.map Grid.ofRows
private theorem box5498_6_gram28_left_eq : splitChild? row5498Orientation.signs box5498_6_gram28_run0 0 0 3 8 (66641564686244) false = box5498_6_gram28_left := by decide +kernel

private def box5498_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram28_run0 0 0 3 8 (66641564686244) true).map Grid.toRows)
private def box5498_6_gram28_right : Option (Grid 12) := box5498_6_gram28_rightRows.map Grid.ofRows
private theorem box5498_6_gram28_right_eq : splitChild? row5498Orientation.signs box5498_6_gram28_run0 0 0 3 8 (66641564686244) true = box5498_6_gram28_right := by decide +kernel

private def box5498_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram28_left.bind (run row5498Orientation.signs 2 0x53878073))).map Grid.toRows)
private def box5498_6_gram29_run0 : Option (Grid 12) := box5498_6_gram29_run0Rows.map Grid.ofRows
private theorem box5498_6_gram29_run0_eq : (box5498_6_gram28_left.bind (run row5498Orientation.signs 2 0x53878073)) = box5498_6_gram29_run0 := by decide +kernel

private theorem box5498_6_gram29_run : box5498_6_gram28_left.bind (run row5498Orientation.signs 2 0x53878073) = box5498_6_gram29_run0 :=
  box5498_6_gram29_run0_eq

private def box5498_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram29_run0 0 0 2 3 (81195570124292) false).map Grid.toRows)
private def box5498_6_gram29_left : Option (Grid 12) := box5498_6_gram29_leftRows.map Grid.ofRows
private theorem box5498_6_gram29_left_eq : splitChild? row5498Orientation.signs box5498_6_gram29_run0 0 0 2 3 (81195570124292) false = box5498_6_gram29_left := by decide +kernel

private def box5498_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram29_run0 0 0 2 3 (81195570124292) true).map Grid.toRows)
private def box5498_6_gram29_right : Option (Grid 12) := box5498_6_gram29_rightRows.map Grid.ofRows
private theorem box5498_6_gram29_right_eq : splitChild? row5498Orientation.signs box5498_6_gram29_run0 0 0 2 3 (81195570124292) true = box5498_6_gram29_right := by decide +kernel

private def box5498_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram29_left.bind (run row5498Orientation.signs 8 0x50627231213071838132326121306032))).map Grid.toRows)
private def box5498_6_gram30_run0 : Option (Grid 12) := box5498_6_gram30_run0Rows.map Grid.ofRows
private theorem box5498_6_gram30_run0_eq : (box5498_6_gram29_left.bind (run row5498Orientation.signs 8 0x50627231213071838132326121306032)) = box5498_6_gram30_run0 := by decide +kernel

private theorem box5498_6_gram30_run : box5498_6_gram29_left.bind (run row5498Orientation.signs 8 0x50627231213071838132326121306032) = box5498_6_gram30_run0 :=
  box5498_6_gram30_run0_eq

private def box5498_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram30_run0 0 0 2 8 (-136507749586644) false).map Grid.toRows)
private def box5498_6_gram30_left : Option (Grid 12) := box5498_6_gram30_leftRows.map Grid.ofRows
private theorem box5498_6_gram30_left_eq : splitChild? row5498Orientation.signs box5498_6_gram30_run0 0 0 2 8 (-136507749586644) false = box5498_6_gram30_left := by decide +kernel

private def box5498_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram30_run0 0 0 2 8 (-136507749586644) true).map Grid.toRows)
private def box5498_6_gram30_right : Option (Grid 12) := box5498_6_gram30_rightRows.map Grid.ofRows
private theorem box5498_6_gram30_right_eq : splitChild? row5498Orientation.signs box5498_6_gram30_run0 0 0 2 8 (-136507749586644) true = box5498_6_gram30_right := by decide +kernel

private def box5498_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram30_left.bind (run row5498Orientation.signs 4 0x7285758353825320))).map Grid.toRows)
private def box5498_6_gram31_run0 : Option (Grid 12) := box5498_6_gram31_run0Rows.map Grid.ofRows
private theorem box5498_6_gram31_run0_eq : (box5498_6_gram30_left.bind (run row5498Orientation.signs 4 0x7285758353825320)) = box5498_6_gram31_run0 := by decide +kernel

private theorem box5498_6_gram31_run : box5498_6_gram30_left.bind (run row5498Orientation.signs 4 0x7285758353825320) = box5498_6_gram31_run0 :=
  box5498_6_gram31_run0_eq

def box5498_6_gram31 : Tree 12 := .close 4 0x7285758353825320
private theorem box5498_6_gram31_checked : box5498_6_gram31.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram30_left = true :=
  Tree.checkToFrom_close_eq box5498_6_gram31_run (by decide +kernel)

private def box5498_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram30_right.bind (run row5498Orientation.signs 4 0x7285758353825320))).map Grid.toRows)
private def box5498_6_gram32_run0 : Option (Grid 12) := box5498_6_gram32_run0Rows.map Grid.ofRows
private theorem box5498_6_gram32_run0_eq : (box5498_6_gram30_right.bind (run row5498Orientation.signs 4 0x7285758353825320)) = box5498_6_gram32_run0 := by decide +kernel

private theorem box5498_6_gram32_run : box5498_6_gram30_right.bind (run row5498Orientation.signs 4 0x7285758353825320) = box5498_6_gram32_run0 :=
  box5498_6_gram32_run0_eq

def box5498_6_gram32 : Tree 12 := .close 4 0x7285758353825320
private theorem box5498_6_gram32_checked : box5498_6_gram32.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram30_right = true :=
  Tree.checkToFrom_close_eq box5498_6_gram32_run (by decide +kernel)

def box5498_6_gram30 : Tree 12 := .split 8 0x50627231213071838132326121306032 2 8 (-136507749586644) box5498_6_gram31 box5498_6_gram32
private theorem box5498_6_gram30_checked : box5498_6_gram30.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram29_left = true :=
  Tree.checkToFrom_split_eq box5498_6_gram30_run box5498_6_gram30_left_eq box5498_6_gram30_right_eq box5498_6_gram31_checked box5498_6_gram32_checked

private def box5498_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram29_right.bind (run row5498Orientation.signs 8 0x728072857583708380735382803272318230832053207183506281328032321080626032213032102130))).map Grid.toRows)
private def box5498_6_gram33_run0 : Option (Grid 12) := box5498_6_gram33_run0Rows.map Grid.ofRows
private theorem box5498_6_gram33_run0_eq : (box5498_6_gram29_right.bind (run row5498Orientation.signs 8 0x728072857583708380735382803272318230832053207183506281328032321080626032213032102130)) = box5498_6_gram33_run0 := by decide +kernel

private def box5498_6_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram33_run0.bind (run row5498Orientation.signs 8 0x7280728575837083807353828032723182308320532071835062))).map Grid.toRows)
private def box5498_6_gram33_run8 : Option (Grid 12) := box5498_6_gram33_run8Rows.map Grid.ofRows
private theorem box5498_6_gram33_run8_eq : (box5498_6_gram33_run0.bind (run row5498Orientation.signs 8 0x7280728575837083807353828032723182308320532071835062)) = box5498_6_gram33_run8 := by decide +kernel

private def box5498_6_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram33_run8.bind (run row5498Orientation.signs 5 0x72807285758370838073))).map Grid.toRows)
private def box5498_6_gram33_run16 : Option (Grid 12) := box5498_6_gram33_run16Rows.map Grid.ofRows
private theorem box5498_6_gram33_run16_eq : (box5498_6_gram33_run8.bind (run row5498Orientation.signs 5 0x72807285758370838073)) = box5498_6_gram33_run16 := by decide +kernel

private theorem box5498_6_gram33_run : box5498_6_gram29_right.bind (run row5498Orientation.signs 21 0x728072857583708380735382803272318230832053207183506281328032321080626032213032102130) = box5498_6_gram33_run16 :=
  run_from_eq row5498Orientation.signs 8 13 0x728072857583708380735382803272318230832053207183506281328032321080626032213032102130 box5498_6_gram33_run0_eq (run_from_eq row5498Orientation.signs 8 5 0x7280728575837083807353828032723182308320532071835062 box5498_6_gram33_run8_eq (box5498_6_gram33_run16_eq))

def box5498_6_gram33 : Tree 12 := .close 21 0x728072857583708380735382803272318230832053207183506281328032321080626032213032102130
private theorem box5498_6_gram33_checked : box5498_6_gram33.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram29_right = true :=
  Tree.checkToFrom_close_eq box5498_6_gram33_run (by decide +kernel)

def box5498_6_gram29 : Tree 12 := .split 2 0x53878073 2 3 (81195570124292) box5498_6_gram30 box5498_6_gram33
private theorem box5498_6_gram29_checked : box5498_6_gram29.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram28_left = true :=
  Tree.checkToFrom_split_eq box5498_6_gram29_run box5498_6_gram29_left_eq box5498_6_gram29_right_eq box5498_6_gram30_checked box5498_6_gram33_checked

private theorem box5498_6_gram34_run : box5498_6_gram28_right.bind (run row5498Orientation.signs 0 0x0) = box5498_6_gram28_right :=
  run_from_zero row5498Orientation.signs 0 box5498_6_gram28_right

private def box5498_6_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram28_right 0 0 2 3 (81195570124292) false).map Grid.toRows)
private def box5498_6_gram34_left : Option (Grid 12) := box5498_6_gram34_leftRows.map Grid.ofRows
private theorem box5498_6_gram34_left_eq : splitChild? row5498Orientation.signs box5498_6_gram28_right 0 0 2 3 (81195570124292) false = box5498_6_gram34_left := by decide +kernel

private def box5498_6_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram28_right 0 0 2 3 (81195570124292) true).map Grid.toRows)
private def box5498_6_gram34_right : Option (Grid 12) := box5498_6_gram34_rightRows.map Grid.ofRows
private theorem box5498_6_gram34_right_eq : splitChild? row5498Orientation.signs box5498_6_gram28_right 0 0 2 3 (81195570124292) true = box5498_6_gram34_right := by decide +kernel

private def box5498_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram34_left.bind (run row5498Orientation.signs 8 0x817383728132713272312130728571838372813232617231754021307285403175407483718350624381403181324381326161302163658286328132603232612130))).map Grid.toRows)
private def box5498_6_gram35_run0 : Option (Grid 12) := box5498_6_gram35_run0Rows.map Grid.ofRows
private theorem box5498_6_gram35_run0_eq : (box5498_6_gram34_left.bind (run row5498Orientation.signs 8 0x817383728132713272312130728571838372813232617231754021307285403175407483718350624381403181324381326161302163658286328132603232612130)) = box5498_6_gram35_run0 := by decide +kernel

private def box5498_6_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram35_run0.bind (run row5498Orientation.signs 8 0x8173837281327132723121307285718383728132326172317540213072854031754074837183506243814031813243813261))).map Grid.toRows)
private def box5498_6_gram35_run8 : Option (Grid 12) := box5498_6_gram35_run8Rows.map Grid.ofRows
private theorem box5498_6_gram35_run8_eq : (box5498_6_gram35_run0.bind (run row5498Orientation.signs 8 0x8173837281327132723121307285718383728132326172317540213072854031754074837183506243814031813243813261)) = box5498_6_gram35_run8 := by decide +kernel

private def box5498_6_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram35_run8.bind (run row5498Orientation.signs 8 0x81738372813271327231213072857183837281323261723175402130728540317540))).map Grid.toRows)
private def box5498_6_gram35_run16 : Option (Grid 12) := box5498_6_gram35_run16Rows.map Grid.ofRows
private theorem box5498_6_gram35_run16_eq : (box5498_6_gram35_run8.bind (run row5498Orientation.signs 8 0x81738372813271327231213072857183837281323261723175402130728540317540)) = box5498_6_gram35_run16 := by decide +kernel

private def box5498_6_gram35_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram35_run16.bind (run row5498Orientation.signs 8 0x817383728132713272312130728571838372))).map Grid.toRows)
private def box5498_6_gram35_run24 : Option (Grid 12) := box5498_6_gram35_run24Rows.map Grid.ofRows
private theorem box5498_6_gram35_run24_eq : (box5498_6_gram35_run16.bind (run row5498Orientation.signs 8 0x817383728132713272312130728571838372)) = box5498_6_gram35_run24 := by decide +kernel

private def box5498_6_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram35_run24.bind (run row5498Orientation.signs 1 0x8173))).map Grid.toRows)
private def box5498_6_gram35_run32 : Option (Grid 12) := box5498_6_gram35_run32Rows.map Grid.ofRows
private theorem box5498_6_gram35_run32_eq : (box5498_6_gram35_run24.bind (run row5498Orientation.signs 1 0x8173)) = box5498_6_gram35_run32 := by decide +kernel

private theorem box5498_6_gram35_run : box5498_6_gram34_left.bind (run row5498Orientation.signs 33 0x817383728132713272312130728571838372813232617231754021307285403175407483718350624381403181324381326161302163658286328132603232612130) = box5498_6_gram35_run32 :=
  run_from_eq row5498Orientation.signs 8 25 0x817383728132713272312130728571838372813232617231754021307285403175407483718350624381403181324381326161302163658286328132603232612130 box5498_6_gram35_run0_eq (run_from_eq row5498Orientation.signs 8 17 0x8173837281327132723121307285718383728132326172317540213072854031754074837183506243814031813243813261 box5498_6_gram35_run8_eq (run_from_eq row5498Orientation.signs 8 9 0x81738372813271327231213072857183837281323261723175402130728540317540 box5498_6_gram35_run16_eq (run_from_eq row5498Orientation.signs 8 1 0x817383728132713272312130728571838372 box5498_6_gram35_run24_eq (box5498_6_gram35_run32_eq))))

def box5498_6_gram35 : Tree 12 := .close 33 0x817383728132713272312130728571838372813232617231754021307285403175407483718350624381403181324381326161302163658286328132603232612130
private theorem box5498_6_gram35_checked : box5498_6_gram35.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram34_left = true :=
  Tree.checkToFrom_close_eq box5498_6_gram35_run (by decide +kernel)

private def box5498_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram34_right.bind (run row5498Orientation.signs 8 0x83212130817381327132728572317540321074837183506260324381403165828632813243812130321081322130321081622130))).map Grid.toRows)
private def box5498_6_gram36_run0 : Option (Grid 12) := box5498_6_gram36_run0Rows.map Grid.ofRows
private theorem box5498_6_gram36_run0_eq : (box5498_6_gram34_right.bind (run row5498Orientation.signs 8 0x83212130817381327132728572317540321074837183506260324381403165828632813243812130321081322130321081622130)) = box5498_6_gram36_run0 := by decide +kernel

private def box5498_6_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram36_run0.bind (run row5498Orientation.signs 8 0x832121308173813271327285723175403210748371835062603243814031658286328132))).map Grid.toRows)
private def box5498_6_gram36_run8 : Option (Grid 12) := box5498_6_gram36_run8Rows.map Grid.ofRows
private theorem box5498_6_gram36_run8_eq : (box5498_6_gram36_run0.bind (run row5498Orientation.signs 8 0x832121308173813271327285723175403210748371835062603243814031658286328132)) = box5498_6_gram36_run8 := by decide +kernel

private def box5498_6_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram36_run8.bind (run row5498Orientation.signs 8 0x8321213081738132713272857231754032107483))).map Grid.toRows)
private def box5498_6_gram36_run16 : Option (Grid 12) := box5498_6_gram36_run16Rows.map Grid.ofRows
private theorem box5498_6_gram36_run16_eq : (box5498_6_gram36_run8.bind (run row5498Orientation.signs 8 0x8321213081738132713272857231754032107483)) = box5498_6_gram36_run16 := by decide +kernel

private def box5498_6_gram36_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram36_run16.bind (run row5498Orientation.signs 2 0x83212130))).map Grid.toRows)
private def box5498_6_gram36_run24 : Option (Grid 12) := box5498_6_gram36_run24Rows.map Grid.ofRows
private theorem box5498_6_gram36_run24_eq : (box5498_6_gram36_run16.bind (run row5498Orientation.signs 2 0x83212130)) = box5498_6_gram36_run24 := by decide +kernel

private theorem box5498_6_gram36_run : box5498_6_gram34_right.bind (run row5498Orientation.signs 26 0x83212130817381327132728572317540321074837183506260324381403165828632813243812130321081322130321081622130) = box5498_6_gram36_run24 :=
  run_from_eq row5498Orientation.signs 8 18 0x83212130817381327132728572317540321074837183506260324381403165828632813243812130321081322130321081622130 box5498_6_gram36_run0_eq (run_from_eq row5498Orientation.signs 8 10 0x832121308173813271327285723175403210748371835062603243814031658286328132 box5498_6_gram36_run8_eq (run_from_eq row5498Orientation.signs 8 2 0x8321213081738132713272857231754032107483 box5498_6_gram36_run16_eq (box5498_6_gram36_run24_eq)))

def box5498_6_gram36 : Tree 12 := .close 26 0x83212130817381327132728572317540321074837183506260324381403165828632813243812130321081322130321081622130
private theorem box5498_6_gram36_checked : box5498_6_gram36.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram34_right = true :=
  Tree.checkToFrom_close_eq box5498_6_gram36_run (by decide +kernel)

def box5498_6_gram34 : Tree 12 := .split 0 0x0 2 3 (81195570124292) box5498_6_gram35 box5498_6_gram36
private theorem box5498_6_gram34_checked : box5498_6_gram34.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram28_right = true :=
  Tree.checkToFrom_split_eq box5498_6_gram34_run box5498_6_gram34_left_eq box5498_6_gram34_right_eq box5498_6_gram35_checked box5498_6_gram36_checked

def box5498_6_gram28 : Tree 12 := .split 1 0x6582 3 8 (66641564686244) box5498_6_gram29 box5498_6_gram34
private theorem box5498_6_gram28_checked : box5498_6_gram28.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box5498_6_gram28_run box5498_6_gram28_left_eq box5498_6_gram28_right_eq box5498_6_gram29_checked box5498_6_gram34_checked

def box5498_6_gram2 : Tree 12 := .split 0 0x0 2 8 (-159796477886777) box5498_6_gram3 box5498_6_gram28
private theorem box5498_6_gram2_checked : box5498_6_gram2.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box5498_6_gram2_run box5498_6_gram2_left_eq box5498_6_gram2_right_eq box5498_6_gram3_checked box5498_6_gram28_checked

private theorem box5498_6_gram37_run : box5498_6_gram1_right.bind (run row5498Orientation.signs 0 0x0) = box5498_6_gram1_right :=
  run_from_zero row5498Orientation.signs 0 box5498_6_gram1_right

private def box5498_6_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram1_right 0 0 3 8 (159796477886776) false).map Grid.toRows)
private def box5498_6_gram37_left : Option (Grid 12) := box5498_6_gram37_leftRows.map Grid.ofRows
private theorem box5498_6_gram37_left_eq : splitChild? row5498Orientation.signs box5498_6_gram1_right 0 0 3 8 (159796477886776) false = box5498_6_gram37_left := by decide +kernel

private def box5498_6_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram1_right 0 0 3 8 (159796477886776) true).map Grid.toRows)
private def box5498_6_gram37_right : Option (Grid 12) := box5498_6_gram37_rightRows.map Grid.ofRows
private theorem box5498_6_gram37_right_eq : splitChild? row5498Orientation.signs box5498_6_gram1_right 0 0 3 8 (159796477886776) true = box5498_6_gram37_right := by decide +kernel

private def box5498_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram37_left.bind (run row5498Orientation.signs 1 0x7183))).map Grid.toRows)
private def box5498_6_gram38_run0 : Option (Grid 12) := box5498_6_gram38_run0Rows.map Grid.ofRows
private theorem box5498_6_gram38_run0_eq : (box5498_6_gram37_left.bind (run row5498Orientation.signs 1 0x7183)) = box5498_6_gram38_run0 := by decide +kernel

private theorem box5498_6_gram38_run : box5498_6_gram37_left.bind (run row5498Orientation.signs 1 0x7183) = box5498_6_gram38_run0 :=
  box5498_6_gram38_run0_eq

private def box5498_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram38_run0 0 0 2 8 (-159796477886777) false).map Grid.toRows)
private def box5498_6_gram38_left : Option (Grid 12) := box5498_6_gram38_leftRows.map Grid.ofRows
private theorem box5498_6_gram38_left_eq : splitChild? row5498Orientation.signs box5498_6_gram38_run0 0 0 2 8 (-159796477886777) false = box5498_6_gram38_left := by decide +kernel

private def box5498_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram38_run0 0 0 2 8 (-159796477886777) true).map Grid.toRows)
private def box5498_6_gram38_right : Option (Grid 12) := box5498_6_gram38_rightRows.map Grid.ofRows
private theorem box5498_6_gram38_right_eq : splitChild? row5498Orientation.signs box5498_6_gram38_run0 0 0 2 8 (-159796477886777) true = box5498_6_gram38_right := by decide +kernel

private def box5498_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram38_left.bind (run row5498Orientation.signs 2 0x42858652))).map Grid.toRows)
private def box5498_6_gram39_run0 : Option (Grid 12) := box5498_6_gram39_run0Rows.map Grid.ofRows
private theorem box5498_6_gram39_run0_eq : (box5498_6_gram38_left.bind (run row5498Orientation.signs 2 0x42858652)) = box5498_6_gram39_run0 := by decide +kernel

private theorem box5498_6_gram39_run : box5498_6_gram38_left.bind (run row5498Orientation.signs 2 0x42858652) = box5498_6_gram39_run0 :=
  box5498_6_gram39_run0_eq

private def box5498_6_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram39_run0 0 0 2 3 (81195570124292) false).map Grid.toRows)
private def box5498_6_gram39_left : Option (Grid 12) := box5498_6_gram39_leftRows.map Grid.ofRows
private theorem box5498_6_gram39_left_eq : splitChild? row5498Orientation.signs box5498_6_gram39_run0 0 0 2 3 (81195570124292) false = box5498_6_gram39_left := by decide +kernel

private def box5498_6_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram39_run0 0 0 2 3 (81195570124292) true).map Grid.toRows)
private def box5498_6_gram39_right : Option (Grid 12) := box5498_6_gram39_rightRows.map Grid.ofRows
private theorem box5498_6_gram39_right_eq : splitChild? row5498Orientation.signs box5498_6_gram39_run0 0 0 2 3 (81195570124292) true = box5498_6_gram39_right := by decide +kernel

private def box5498_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram39_left.bind (run row5498Orientation.signs 8 0xb0622130326161302130b2836032326121303261613021306032))).map Grid.toRows)
private def box5498_6_gram40_run0 : Option (Grid 12) := box5498_6_gram40_run0Rows.map Grid.ofRows
private theorem box5498_6_gram40_run0_eq : (box5498_6_gram39_left.bind (run row5498Orientation.signs 8 0xb0622130326161302130b2836032326121303261613021306032)) = box5498_6_gram40_run0 := by decide +kernel

private def box5498_6_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram40_run0.bind (run row5498Orientation.signs 5 0xb0622130326161302130))).map Grid.toRows)
private def box5498_6_gram40_run8 : Option (Grid 12) := box5498_6_gram40_run8Rows.map Grid.ofRows
private theorem box5498_6_gram40_run8_eq : (box5498_6_gram40_run0.bind (run row5498Orientation.signs 5 0xb0622130326161302130)) = box5498_6_gram40_run8 := by decide +kernel

private theorem box5498_6_gram40_run : box5498_6_gram39_left.bind (run row5498Orientation.signs 13 0xb0622130326161302130b2836032326121303261613021306032) = box5498_6_gram40_run8 :=
  run_from_eq row5498Orientation.signs 8 5 0xb0622130326161302130b2836032326121303261613021306032 box5498_6_gram40_run0_eq (box5498_6_gram40_run8_eq)

private def box5498_6_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram40_run8 0 0 2 8 (-183085206186910) false).map Grid.toRows)
private def box5498_6_gram40_left : Option (Grid 12) := box5498_6_gram40_leftRows.map Grid.ofRows
private theorem box5498_6_gram40_left_eq : splitChild? row5498Orientation.signs box5498_6_gram40_run8 0 0 2 8 (-183085206186910) false = box5498_6_gram40_left := by decide +kernel

private def box5498_6_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram40_run8 0 0 2 8 (-183085206186910) true).map Grid.toRows)
private def box5498_6_gram40_right : Option (Grid 12) := box5498_6_gram40_rightRows.map Grid.ofRows
private theorem box5498_6_gram40_right_eq : splitChild? row5498Orientation.signs box5498_6_gram40_run8 0 0 2 8 (-183085206186910) true = box5498_6_gram40_right := by decide +kernel

private def box5498_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram40_left.bind (run row5498Orientation.signs 8 0x10636152513251205063538775b0b5825362b0625062b283658286528632))).map Grid.toRows)
private def box5498_6_gram41_run0 : Option (Grid 12) := box5498_6_gram41_run0Rows.map Grid.ofRows
private theorem box5498_6_gram41_run0_eq : (box5498_6_gram40_left.bind (run row5498Orientation.signs 8 0x10636152513251205063538775b0b5825362b0625062b283658286528632)) = box5498_6_gram41_run0 := by decide +kernel

private def box5498_6_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram41_run0.bind (run row5498Orientation.signs 7 0x10636152513251205063538775b0))).map Grid.toRows)
private def box5498_6_gram41_run8 : Option (Grid 12) := box5498_6_gram41_run8Rows.map Grid.ofRows
private theorem box5498_6_gram41_run8_eq : (box5498_6_gram41_run0.bind (run row5498Orientation.signs 7 0x10636152513251205063538775b0)) = box5498_6_gram41_run8 := by decide +kernel

private theorem box5498_6_gram41_run : box5498_6_gram40_left.bind (run row5498Orientation.signs 15 0x10636152513251205063538775b0b5825362b0625062b283658286528632) = box5498_6_gram41_run8 :=
  run_from_eq row5498Orientation.signs 8 7 0x10636152513251205063538775b0b5825362b0625062b283658286528632 box5498_6_gram41_run0_eq (box5498_6_gram41_run8_eq)

def box5498_6_gram41 : Tree 12 := .close 15 0x10636152513251205063538775b0b5825362b0625062b283658286528632
private theorem box5498_6_gram41_checked : box5498_6_gram41.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram40_left = true :=
  Tree.checkToFrom_close_eq box5498_6_gram41_run (by decide +kernel)

private def box5498_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram40_right.bind (run row5498Orientation.signs 4 0x5062658281628632))).map Grid.toRows)
private def box5498_6_gram42_run0 : Option (Grid 12) := box5498_6_gram42_run0Rows.map Grid.ofRows
private theorem box5498_6_gram42_run0_eq : (box5498_6_gram40_right.bind (run row5498Orientation.signs 4 0x5062658281628632)) = box5498_6_gram42_run0 := by decide +kernel

private theorem box5498_6_gram42_run : box5498_6_gram40_right.bind (run row5498Orientation.signs 4 0x5062658281628632) = box5498_6_gram42_run0 :=
  box5498_6_gram42_run0_eq

private def box5498_6_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram42_run0 0 0 3 8 (136507749586643) false).map Grid.toRows)
private def box5498_6_gram42_left : Option (Grid 12) := box5498_6_gram42_leftRows.map Grid.ofRows
private theorem box5498_6_gram42_left_eq : splitChild? row5498Orientation.signs box5498_6_gram42_run0 0 0 3 8 (136507749586643) false = box5498_6_gram42_left := by decide +kernel

private def box5498_6_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram42_run0 0 0 3 8 (136507749586643) true).map Grid.toRows)
private def box5498_6_gram42_right : Option (Grid 12) := box5498_6_gram42_rightRows.map Grid.ofRows
private theorem box5498_6_gram42_right_eq : splitChild? row5498Orientation.signs box5498_6_gram42_run0 0 0 3 8 (136507749586643) true = box5498_6_gram42_right := by decide +kernel

private def box5498_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram42_left.bind (run row5498Orientation.signs 8 0x54324321532042b85387b4707540407140317483438171838132))).map Grid.toRows)
private def box5498_6_gram43_run0 : Option (Grid 12) := box5498_6_gram43_run0Rows.map Grid.ofRows
private theorem box5498_6_gram43_run0_eq : (box5498_6_gram42_left.bind (run row5498Orientation.signs 8 0x54324321532042b85387b4707540407140317483438171838132)) = box5498_6_gram43_run0 := by decide +kernel

private def box5498_6_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram43_run0.bind (run row5498Orientation.signs 5 0x54324321532042b85387))).map Grid.toRows)
private def box5498_6_gram43_run8 : Option (Grid 12) := box5498_6_gram43_run8Rows.map Grid.ofRows
private theorem box5498_6_gram43_run8_eq : (box5498_6_gram43_run0.bind (run row5498Orientation.signs 5 0x54324321532042b85387)) = box5498_6_gram43_run8 := by decide +kernel

private theorem box5498_6_gram43_run : box5498_6_gram42_left.bind (run row5498Orientation.signs 13 0x54324321532042b85387b4707540407140317483438171838132) = box5498_6_gram43_run8 :=
  run_from_eq row5498Orientation.signs 8 5 0x54324321532042b85387b4707540407140317483438171838132 box5498_6_gram43_run0_eq (box5498_6_gram43_run8_eq)

def box5498_6_gram43 : Tree 12 := .close 13 0x54324321532042b85387b4707540407140317483438171838132
private theorem box5498_6_gram43_checked : box5498_6_gram43.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram42_left = true :=
  Tree.checkToFrom_close_eq box5498_6_gram43_run (by decide +kernel)

private def box5498_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram42_right.bind (run row5498Orientation.signs 8 0x21b6b184b471b4707483b173b162b062438140314387b28371838173))).map Grid.toRows)
private def box5498_6_gram44_run0 : Option (Grid 12) := box5498_6_gram44_run0Rows.map Grid.ofRows
private theorem box5498_6_gram44_run0_eq : (box5498_6_gram42_right.bind (run row5498Orientation.signs 8 0x21b6b184b471b4707483b173b162b062438140314387b28371838173)) = box5498_6_gram44_run0 := by decide +kernel

private def box5498_6_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram44_run0.bind (run row5498Orientation.signs 6 0x21b6b184b471b4707483b173))).map Grid.toRows)
private def box5498_6_gram44_run8 : Option (Grid 12) := box5498_6_gram44_run8Rows.map Grid.ofRows
private theorem box5498_6_gram44_run8_eq : (box5498_6_gram44_run0.bind (run row5498Orientation.signs 6 0x21b6b184b471b4707483b173)) = box5498_6_gram44_run8 := by decide +kernel

private theorem box5498_6_gram44_run : box5498_6_gram42_right.bind (run row5498Orientation.signs 14 0x21b6b184b471b4707483b173b162b062438140314387b28371838173) = box5498_6_gram44_run8 :=
  run_from_eq row5498Orientation.signs 8 6 0x21b6b184b471b4707483b173b162b062438140314387b28371838173 box5498_6_gram44_run0_eq (box5498_6_gram44_run8_eq)

def box5498_6_gram44 : Tree 12 := .close 14 0x21b6b184b471b4707483b173b162b062438140314387b28371838173
private theorem box5498_6_gram44_checked : box5498_6_gram44.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram42_right = true :=
  Tree.checkToFrom_close_eq box5498_6_gram44_run (by decide +kernel)

def box5498_6_gram42 : Tree 12 := .split 4 0x5062658281628632 3 8 (136507749586643) box5498_6_gram43 box5498_6_gram44
private theorem box5498_6_gram42_checked : box5498_6_gram42.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram40_right = true :=
  Tree.checkToFrom_split_eq box5498_6_gram42_run box5498_6_gram42_left_eq box5498_6_gram42_right_eq box5498_6_gram43_checked box5498_6_gram44_checked

def box5498_6_gram40 : Tree 12 := .split 13 0xb0622130326161302130b2836032326121303261613021306032 2 8 (-183085206186910) box5498_6_gram41 box5498_6_gram42
private theorem box5498_6_gram40_checked : box5498_6_gram40.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram39_left = true :=
  Tree.checkToFrom_split_eq box5498_6_gram40_run box5498_6_gram40_left_eq box5498_6_gram40_right_eq box5498_6_gram41_checked box5498_6_gram42_checked

private def box5498_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram39_right.bind (run row5498Orientation.signs 8 0xb06250626132603221303210658286322130321021303210b2832130))).map Grid.toRows)
private def box5498_6_gram45_run0 : Option (Grid 12) := box5498_6_gram45_run0Rows.map Grid.ofRows
private theorem box5498_6_gram45_run0_eq : (box5498_6_gram39_right.bind (run row5498Orientation.signs 8 0xb06250626132603221303210658286322130321021303210b2832130)) = box5498_6_gram45_run0 := by decide +kernel

private def box5498_6_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram45_run0.bind (run row5498Orientation.signs 6 0xb06250626132603221303210))).map Grid.toRows)
private def box5498_6_gram45_run8 : Option (Grid 12) := box5498_6_gram45_run8Rows.map Grid.ofRows
private theorem box5498_6_gram45_run8_eq : (box5498_6_gram45_run0.bind (run row5498Orientation.signs 6 0xb06250626132603221303210)) = box5498_6_gram45_run8 := by decide +kernel

private theorem box5498_6_gram45_run : box5498_6_gram39_right.bind (run row5498Orientation.signs 14 0xb06250626132603221303210658286322130321021303210b2832130) = box5498_6_gram45_run8 :=
  run_from_eq row5498Orientation.signs 8 6 0xb06250626132603221303210658286322130321021303210b2832130 box5498_6_gram45_run0_eq (box5498_6_gram45_run8_eq)

private def box5498_6_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram45_run8 0 0 2 8 (-183085206186910) false).map Grid.toRows)
private def box5498_6_gram45_left : Option (Grid 12) := box5498_6_gram45_leftRows.map Grid.ofRows
private theorem box5498_6_gram45_left_eq : splitChild? row5498Orientation.signs box5498_6_gram45_run8 0 0 2 8 (-183085206186910) false = box5498_6_gram45_left := by decide +kernel

private def box5498_6_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram45_run8 0 0 2 8 (-183085206186910) true).map Grid.toRows)
private def box5498_6_gram45_right : Option (Grid 12) := box5498_6_gram45_rightRows.map Grid.ofRows
private theorem box5498_6_gram45_right_eq : splitChild? row5498Orientation.signs box5498_6_gram45_run8 0 0 2 8 (-183085206186910) true = box5498_6_gram45_right := by decide +kernel

private def box5498_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram45_left.bind (run row5498Orientation.signs 8 0xb184b453b16281526152b53251325320512053875063653275b05387b3625362b06275b0b283b582658286528632))).map Grid.toRows)
private def box5498_6_gram46_run0 : Option (Grid 12) := box5498_6_gram46_run0Rows.map Grid.ofRows
private theorem box5498_6_gram46_run0_eq : (box5498_6_gram45_left.bind (run row5498Orientation.signs 8 0xb184b453b16281526152b53251325320512053875063653275b05387b3625362b06275b0b283b582658286528632)) = box5498_6_gram46_run0 := by decide +kernel

private def box5498_6_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram46_run0.bind (run row5498Orientation.signs 8 0xb184b453b16281526152b53251325320512053875063653275b05387b362))).map Grid.toRows)
private def box5498_6_gram46_run8 : Option (Grid 12) := box5498_6_gram46_run8Rows.map Grid.ofRows
private theorem box5498_6_gram46_run8_eq : (box5498_6_gram46_run0.bind (run row5498Orientation.signs 8 0xb184b453b16281526152b53251325320512053875063653275b05387b362)) = box5498_6_gram46_run8 := by decide +kernel

private def box5498_6_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram46_run8.bind (run row5498Orientation.signs 7 0xb184b453b16281526152b5325132))).map Grid.toRows)
private def box5498_6_gram46_run16 : Option (Grid 12) := box5498_6_gram46_run16Rows.map Grid.ofRows
private theorem box5498_6_gram46_run16_eq : (box5498_6_gram46_run8.bind (run row5498Orientation.signs 7 0xb184b453b16281526152b5325132)) = box5498_6_gram46_run16 := by decide +kernel

private theorem box5498_6_gram46_run : box5498_6_gram45_left.bind (run row5498Orientation.signs 23 0xb184b453b16281526152b53251325320512053875063653275b05387b3625362b06275b0b283b582658286528632) = box5498_6_gram46_run16 :=
  run_from_eq row5498Orientation.signs 8 15 0xb184b453b16281526152b53251325320512053875063653275b05387b3625362b06275b0b283b582658286528632 box5498_6_gram46_run0_eq (run_from_eq row5498Orientation.signs 8 7 0xb184b453b16281526152b53251325320512053875063653275b05387b362 box5498_6_gram46_run8_eq (box5498_6_gram46_run16_eq))

def box5498_6_gram46 : Tree 12 := .close 23 0xb184b453b16281526152b53251325320512053875063653275b05387b3625362b06275b0b283b582658286528632
private theorem box5498_6_gram46_checked : box5498_6_gram46.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram45_left = true :=
  Tree.checkToFrom_close_eq box5498_6_gram46_run (by decide +kernel)

private def box5498_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram45_right.bind (run row5498Orientation.signs 8 0x403175b0536250624381b582658281628632))).map Grid.toRows)
private def box5498_6_gram47_run0 : Option (Grid 12) := box5498_6_gram47_run0Rows.map Grid.ofRows
private theorem box5498_6_gram47_run0_eq : (box5498_6_gram45_right.bind (run row5498Orientation.signs 8 0x403175b0536250624381b582658281628632)) = box5498_6_gram47_run0 := by decide +kernel

private def box5498_6_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram47_run0.bind (run row5498Orientation.signs 1 0x4031))).map Grid.toRows)
private def box5498_6_gram47_run8 : Option (Grid 12) := box5498_6_gram47_run8Rows.map Grid.ofRows
private theorem box5498_6_gram47_run8_eq : (box5498_6_gram47_run0.bind (run row5498Orientation.signs 1 0x4031)) = box5498_6_gram47_run8 := by decide +kernel

private theorem box5498_6_gram47_run : box5498_6_gram45_right.bind (run row5498Orientation.signs 9 0x403175b0536250624381b582658281628632) = box5498_6_gram47_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0x403175b0536250624381b582658281628632 box5498_6_gram47_run0_eq (box5498_6_gram47_run8_eq)

private def box5498_6_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram47_run8 0 0 3 8 (136507749586643) false).map Grid.toRows)
private def box5498_6_gram47_left : Option (Grid 12) := box5498_6_gram47_leftRows.map Grid.ofRows
private theorem box5498_6_gram47_left_eq : splitChild? row5498Orientation.signs box5498_6_gram47_run8 0 0 3 8 (136507749586643) false = box5498_6_gram47_left := by decide +kernel

private def box5498_6_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram47_run8 0 0 3 8 (136507749586643) true).map Grid.toRows)
private def box5498_6_gram47_right : Option (Grid 12) := box5498_6_gram47_rightRows.map Grid.ofRows
private theorem box5498_6_gram47_right_eq : splitChild? row5498Orientation.signs box5498_6_gram47_run8 0 0 3 8 (136507749586643) true = box5498_6_gram47_right := by decide +kernel

private def box5498_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram47_left.bind (run row5498Orientation.signs 8 0x5142513242515320512042b8506353626532b470538774834381))).map Grid.toRows)
private def box5498_6_gram48_run0 : Option (Grid 12) := box5498_6_gram48_run0Rows.map Grid.ofRows
private theorem box5498_6_gram48_run0_eq : (box5498_6_gram47_left.bind (run row5498Orientation.signs 8 0x5142513242515320512042b8506353626532b470538774834381)) = box5498_6_gram48_run0 := by decide +kernel

private def box5498_6_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram48_run0.bind (run row5498Orientation.signs 5 0x51425132425153205120))).map Grid.toRows)
private def box5498_6_gram48_run8 : Option (Grid 12) := box5498_6_gram48_run8Rows.map Grid.ofRows
private theorem box5498_6_gram48_run8_eq : (box5498_6_gram48_run0.bind (run row5498Orientation.signs 5 0x51425132425153205120)) = box5498_6_gram48_run8 := by decide +kernel

private theorem box5498_6_gram48_run : box5498_6_gram47_left.bind (run row5498Orientation.signs 13 0x5142513242515320512042b8506353626532b470538774834381) = box5498_6_gram48_run8 :=
  run_from_eq row5498Orientation.signs 8 5 0x5142513242515320512042b8506353626532b470538774834381 box5498_6_gram48_run0_eq (box5498_6_gram48_run8_eq)

def box5498_6_gram48 : Tree 12 := .close 13 0x5142513242515320512042b8506353626532b470538774834381
private theorem box5498_6_gram48_checked : box5498_6_gram48.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram47_left = true :=
  Tree.checkToFrom_close_eq box5498_6_gram48_run (by decide +kernel)

private def box5498_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram47_right.bind (run row5498Orientation.signs 8 0xb07474837452b47142717241743140314321421042b87285b1847163b453b582b3625362b162b0624381407140315387438776b37483b2837183658281628632))).map Grid.toRows)
private def box5498_6_gram49_run0 : Option (Grid 12) := box5498_6_gram49_run0Rows.map Grid.ofRows
private theorem box5498_6_gram49_run0_eq : (box5498_6_gram47_right.bind (run row5498Orientation.signs 8 0xb07474837452b47142717241743140314321421042b87285b1847163b453b582b3625362b162b0624381407140315387438776b37483b2837183658281628632)) = box5498_6_gram49_run0 := by decide +kernel

private def box5498_6_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram49_run0.bind (run row5498Orientation.signs 8 0xb07474837452b47142717241743140314321421042b87285b1847163b453b582b3625362b162b0624381407140315387))).map Grid.toRows)
private def box5498_6_gram49_run8 : Option (Grid 12) := box5498_6_gram49_run8Rows.map Grid.ofRows
private theorem box5498_6_gram49_run8_eq : (box5498_6_gram49_run0.bind (run row5498Orientation.signs 8 0xb07474837452b47142717241743140314321421042b87285b1847163b453b582b3625362b162b0624381407140315387)) = box5498_6_gram49_run8 := by decide +kernel

private def box5498_6_gram49_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram49_run8.bind (run row5498Orientation.signs 8 0xb07474837452b47142717241743140314321421042b87285b1847163b453b582))).map Grid.toRows)
private def box5498_6_gram49_run16 : Option (Grid 12) := box5498_6_gram49_run16Rows.map Grid.ofRows
private theorem box5498_6_gram49_run16_eq : (box5498_6_gram49_run8.bind (run row5498Orientation.signs 8 0xb07474837452b47142717241743140314321421042b87285b1847163b453b582)) = box5498_6_gram49_run16 := by decide +kernel

private def box5498_6_gram49_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram49_run16.bind (run row5498Orientation.signs 8 0xb07474837452b4714271724174314031))).map Grid.toRows)
private def box5498_6_gram49_run24 : Option (Grid 12) := box5498_6_gram49_run24Rows.map Grid.ofRows
private theorem box5498_6_gram49_run24_eq : (box5498_6_gram49_run16.bind (run row5498Orientation.signs 8 0xb07474837452b4714271724174314031)) = box5498_6_gram49_run24 := by decide +kernel

private theorem box5498_6_gram49_run : box5498_6_gram47_right.bind (run row5498Orientation.signs 32 0xb07474837452b47142717241743140314321421042b87285b1847163b453b582b3625362b162b0624381407140315387438776b37483b2837183658281628632) = box5498_6_gram49_run24 :=
  run_from_eq row5498Orientation.signs 8 24 0xb07474837452b47142717241743140314321421042b87285b1847163b453b582b3625362b162b0624381407140315387438776b37483b2837183658281628632 box5498_6_gram49_run0_eq (run_from_eq row5498Orientation.signs 8 16 0xb07474837452b47142717241743140314321421042b87285b1847163b453b582b3625362b162b0624381407140315387 box5498_6_gram49_run8_eq (run_from_eq row5498Orientation.signs 8 8 0xb07474837452b47142717241743140314321421042b87285b1847163b453b582 box5498_6_gram49_run16_eq (box5498_6_gram49_run24_eq)))

def box5498_6_gram49 : Tree 12 := .close 32 0xb07474837452b47142717241743140314321421042b87285b1847163b453b582b3625362b162b0624381407140315387438776b37483b2837183658281628632
private theorem box5498_6_gram49_checked : box5498_6_gram49.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram47_right = true :=
  Tree.checkToFrom_close_eq box5498_6_gram49_run (by decide +kernel)

def box5498_6_gram47 : Tree 12 := .split 9 0x403175b0536250624381b582658281628632 3 8 (136507749586643) box5498_6_gram48 box5498_6_gram49
private theorem box5498_6_gram47_checked : box5498_6_gram47.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram45_right = true :=
  Tree.checkToFrom_split_eq box5498_6_gram47_run box5498_6_gram47_left_eq box5498_6_gram47_right_eq box5498_6_gram48_checked box5498_6_gram49_checked

def box5498_6_gram45 : Tree 12 := .split 14 0xb06250626132603221303210658286322130321021303210b2832130 2 8 (-183085206186910) box5498_6_gram46 box5498_6_gram47
private theorem box5498_6_gram45_checked : box5498_6_gram45.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram39_right = true :=
  Tree.checkToFrom_split_eq box5498_6_gram45_run box5498_6_gram45_left_eq box5498_6_gram45_right_eq box5498_6_gram46_checked box5498_6_gram47_checked

def box5498_6_gram39 : Tree 12 := .split 2 0x42858652 2 3 (81195570124292) box5498_6_gram40 box5498_6_gram45
private theorem box5498_6_gram39_checked : box5498_6_gram39.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram38_left = true :=
  Tree.checkToFrom_split_eq box5498_6_gram39_run box5498_6_gram39_left_eq box5498_6_gram39_right_eq box5498_6_gram40_checked box5498_6_gram45_checked

private theorem box5498_6_gram50_run : box5498_6_gram38_right.bind (run row5498Orientation.signs 0 0x0) = box5498_6_gram38_right :=
  run_from_zero row5498Orientation.signs 0 box5498_6_gram38_right

private def box5498_6_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram38_right 0 0 2 3 (81195570124292) false).map Grid.toRows)
private def box5498_6_gram50_left : Option (Grid 12) := box5498_6_gram50_leftRows.map Grid.ofRows
private theorem box5498_6_gram50_left_eq : splitChild? row5498Orientation.signs box5498_6_gram38_right 0 0 2 3 (81195570124292) false = box5498_6_gram50_left := by decide +kernel

private def box5498_6_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram38_right 0 0 2 3 (81195570124292) true).map Grid.toRows)
private def box5498_6_gram50_right : Option (Grid 12) := box5498_6_gram50_rightRows.map Grid.ofRows
private theorem box5498_6_gram50_right_eq : splitChild? row5498Orientation.signs box5498_6_gram38_right 0 0 2 3 (81195570124292) true = box5498_6_gram50_right := by decide +kernel

private def box5498_6_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram50_left.bind (run row5498Orientation.signs 8 0x4381816232617231613021308632603232612130))).map Grid.toRows)
private def box5498_6_gram51_run0 : Option (Grid 12) := box5498_6_gram51_run0Rows.map Grid.ofRows
private theorem box5498_6_gram51_run0_eq : (box5498_6_gram50_left.bind (run row5498Orientation.signs 8 0x4381816232617231613021308632603232612130)) = box5498_6_gram51_run0 := by decide +kernel

private def box5498_6_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram51_run0.bind (run row5498Orientation.signs 2 0x43818162))).map Grid.toRows)
private def box5498_6_gram51_run8 : Option (Grid 12) := box5498_6_gram51_run8Rows.map Grid.ofRows
private theorem box5498_6_gram51_run8_eq : (box5498_6_gram51_run0.bind (run row5498Orientation.signs 2 0x43818162)) = box5498_6_gram51_run8 := by decide +kernel

private theorem box5498_6_gram51_run : box5498_6_gram50_left.bind (run row5498Orientation.signs 10 0x4381816232617231613021308632603232612130) = box5498_6_gram51_run8 :=
  run_from_eq row5498Orientation.signs 8 2 0x4381816232617231613021308632603232612130 box5498_6_gram51_run0_eq (box5498_6_gram51_run8_eq)

private def box5498_6_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram51_run8 0 0 2 8 (-136507749586644) false).map Grid.toRows)
private def box5498_6_gram51_left : Option (Grid 12) := box5498_6_gram51_leftRows.map Grid.ofRows
private theorem box5498_6_gram51_left_eq : splitChild? row5498Orientation.signs box5498_6_gram51_run8 0 0 2 8 (-136507749586644) false = box5498_6_gram51_left := by decide +kernel

private def box5498_6_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram51_run8 0 0 2 8 (-136507749586644) true).map Grid.toRows)
private def box5498_6_gram51_right : Option (Grid 12) := box5498_6_gram51_rightRows.map Grid.ofRows
private theorem box5498_6_gram51_right_eq : splitChild? row5498Orientation.signs box5498_6_gram51_run8 0 0 2 8 (-136507749586644) true = box5498_6_gram51_right := by decide +kernel

private def box5498_6_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram51_left.bind (run row5498Orientation.signs 8 0xb763b372b27176217285b173713275407285403175407483506243816582816286324031))).map Grid.toRows)
private def box5498_6_gram52_run0 : Option (Grid 12) := box5498_6_gram52_run0Rows.map Grid.ofRows
private theorem box5498_6_gram52_run0_eq : (box5498_6_gram51_left.bind (run row5498Orientation.signs 8 0xb763b372b27176217285b173713275407285403175407483506243816582816286324031)) = box5498_6_gram52_run0 := by decide +kernel

private def box5498_6_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram52_run0.bind (run row5498Orientation.signs 8 0xb763b372b27176217285b1737132754072854031))).map Grid.toRows)
private def box5498_6_gram52_run8 : Option (Grid 12) := box5498_6_gram52_run8Rows.map Grid.ofRows
private theorem box5498_6_gram52_run8_eq : (box5498_6_gram52_run0.bind (run row5498Orientation.signs 8 0xb763b372b27176217285b1737132754072854031)) = box5498_6_gram52_run8 := by decide +kernel

private def box5498_6_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram52_run8.bind (run row5498Orientation.signs 2 0xb763b372))).map Grid.toRows)
private def box5498_6_gram52_run16 : Option (Grid 12) := box5498_6_gram52_run16Rows.map Grid.ofRows
private theorem box5498_6_gram52_run16_eq : (box5498_6_gram52_run8.bind (run row5498Orientation.signs 2 0xb763b372)) = box5498_6_gram52_run16 := by decide +kernel

private theorem box5498_6_gram52_run : box5498_6_gram51_left.bind (run row5498Orientation.signs 18 0xb763b372b27176217285b173713275407285403175407483506243816582816286324031) = box5498_6_gram52_run16 :=
  run_from_eq row5498Orientation.signs 8 10 0xb763b372b27176217285b173713275407285403175407483506243816582816286324031 box5498_6_gram52_run0_eq (run_from_eq row5498Orientation.signs 8 2 0xb763b372b27176217285b1737132754072854031 box5498_6_gram52_run8_eq (box5498_6_gram52_run16_eq))

def box5498_6_gram52 : Tree 12 := .close 18 0xb763b372b27176217285b173713275407285403175407483506243816582816286324031
private theorem box5498_6_gram52_checked : box5498_6_gram52.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram51_left = true :=
  Tree.checkToFrom_close_eq box5498_6_gram52_run (by decide +kernel)

private def box5498_6_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram51_right.bind (run row5498Orientation.signs 8 0x3287728575847483728343818321213081628632))).map Grid.toRows)
private def box5498_6_gram53_run0 : Option (Grid 12) := box5498_6_gram53_run0Rows.map Grid.ofRows
private theorem box5498_6_gram53_run0_eq : (box5498_6_gram51_right.bind (run row5498Orientation.signs 8 0x3287728575847483728343818321213081628632)) = box5498_6_gram53_run0 := by decide +kernel

private def box5498_6_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram53_run0.bind (run row5498Orientation.signs 2 0x32877285))).map Grid.toRows)
private def box5498_6_gram53_run8 : Option (Grid 12) := box5498_6_gram53_run8Rows.map Grid.ofRows
private theorem box5498_6_gram53_run8_eq : (box5498_6_gram53_run0.bind (run row5498Orientation.signs 2 0x32877285)) = box5498_6_gram53_run8 := by decide +kernel

private theorem box5498_6_gram53_run : box5498_6_gram51_right.bind (run row5498Orientation.signs 10 0x3287728575847483728343818321213081628632) = box5498_6_gram53_run8 :=
  run_from_eq row5498Orientation.signs 8 2 0x3287728575847483728343818321213081628632 box5498_6_gram53_run0_eq (box5498_6_gram53_run8_eq)

def box5498_6_gram53 : Tree 12 := .close 10 0x3287728575847483728343818321213081628632
private theorem box5498_6_gram53_checked : box5498_6_gram53.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram51_right = true :=
  Tree.checkToFrom_close_eq box5498_6_gram53_run (by decide +kernel)

def box5498_6_gram51 : Tree 12 := .split 10 0x4381816232617231613021308632603232612130 2 8 (-136507749586644) box5498_6_gram52 box5498_6_gram53
private theorem box5498_6_gram51_checked : box5498_6_gram51.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram50_left = true :=
  Tree.checkToFrom_split_eq box5498_6_gram51_run box5498_6_gram51_left_eq box5498_6_gram51_right_eq box5498_6_gram52_checked box5498_6_gram53_checked

private def box5498_6_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram50_right.bind (run row5498Orientation.signs 8 0x72314031321074835062603243812130321065828162863221303210213032102130321021303210))).map Grid.toRows)
private def box5498_6_gram54_run0 : Option (Grid 12) := box5498_6_gram54_run0Rows.map Grid.ofRows
private theorem box5498_6_gram54_run0_eq : (box5498_6_gram50_right.bind (run row5498Orientation.signs 8 0x72314031321074835062603243812130321065828162863221303210213032102130321021303210)) = box5498_6_gram54_run0 := by decide +kernel

private def box5498_6_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram54_run0.bind (run row5498Orientation.signs 8 0x723140313210748350626032438121303210658281628632))).map Grid.toRows)
private def box5498_6_gram54_run8 : Option (Grid 12) := box5498_6_gram54_run8Rows.map Grid.ofRows
private theorem box5498_6_gram54_run8_eq : (box5498_6_gram54_run0.bind (run row5498Orientation.signs 8 0x723140313210748350626032438121303210658281628632)) = box5498_6_gram54_run8 := by decide +kernel

private def box5498_6_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram54_run8.bind (run row5498Orientation.signs 4 0x7231403132107483))).map Grid.toRows)
private def box5498_6_gram54_run16 : Option (Grid 12) := box5498_6_gram54_run16Rows.map Grid.ofRows
private theorem box5498_6_gram54_run16_eq : (box5498_6_gram54_run8.bind (run row5498Orientation.signs 4 0x7231403132107483)) = box5498_6_gram54_run16 := by decide +kernel

private theorem box5498_6_gram54_run : box5498_6_gram50_right.bind (run row5498Orientation.signs 20 0x72314031321074835062603243812130321065828162863221303210213032102130321021303210) = box5498_6_gram54_run16 :=
  run_from_eq row5498Orientation.signs 8 12 0x72314031321074835062603243812130321065828162863221303210213032102130321021303210 box5498_6_gram54_run0_eq (run_from_eq row5498Orientation.signs 8 4 0x723140313210748350626032438121303210658281628632 box5498_6_gram54_run8_eq (box5498_6_gram54_run16_eq))

private def box5498_6_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram54_run16 0 0 2 8 (-136507749586644) false).map Grid.toRows)
private def box5498_6_gram54_left : Option (Grid 12) := box5498_6_gram54_leftRows.map Grid.ofRows
private theorem box5498_6_gram54_left_eq : splitChild? row5498Orientation.signs box5498_6_gram54_run16 0 0 2 8 (-136507749586644) false = box5498_6_gram54_left := by decide +kernel

private def box5498_6_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram54_run16 0 0 2 8 (-136507749586644) true).map Grid.toRows)
private def box5498_6_gram54_right : Option (Grid 12) := box5498_6_gram54_rightRows.map Grid.ofRows
private theorem box5498_6_gram54_right_eq : splitChild? row5498Orientation.signs box5498_6_gram54_run16 0 0 2 8 (-136507749586644) true = box5498_6_gram54_right := by decide +kernel

private def box5498_6_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram54_left.bind (run row5498Orientation.signs 8 0x21b6b184b274b47242717480713280314031432142b87285b2838062863275404210))).map Grid.toRows)
private def box5498_6_gram55_run0 : Option (Grid 12) := box5498_6_gram55_run0Rows.map Grid.ofRows
private theorem box5498_6_gram55_run0_eq : (box5498_6_gram54_left.bind (run row5498Orientation.signs 8 0x21b6b184b274b47242717480713280314031432142b87285b2838062863275404210)) = box5498_6_gram55_run0 := by decide +kernel

private def box5498_6_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram55_run0.bind (run row5498Orientation.signs 8 0x21b6b184b274b47242717480713280314031))).map Grid.toRows)
private def box5498_6_gram55_run8 : Option (Grid 12) := box5498_6_gram55_run8Rows.map Grid.ofRows
private theorem box5498_6_gram55_run8_eq : (box5498_6_gram55_run0.bind (run row5498Orientation.signs 8 0x21b6b184b274b47242717480713280314031)) = box5498_6_gram55_run8 := by decide +kernel

private def box5498_6_gram55_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram55_run8.bind (run row5498Orientation.signs 1 0x21b6))).map Grid.toRows)
private def box5498_6_gram55_run16 : Option (Grid 12) := box5498_6_gram55_run16Rows.map Grid.ofRows
private theorem box5498_6_gram55_run16_eq : (box5498_6_gram55_run8.bind (run row5498Orientation.signs 1 0x21b6)) = box5498_6_gram55_run16 := by decide +kernel

private theorem box5498_6_gram55_run : box5498_6_gram54_left.bind (run row5498Orientation.signs 17 0x21b6b184b274b47242717480713280314031432142b87285b2838062863275404210) = box5498_6_gram55_run16 :=
  run_from_eq row5498Orientation.signs 8 9 0x21b6b184b274b47242717480713280314031432142b87285b2838062863275404210 box5498_6_gram55_run0_eq (run_from_eq row5498Orientation.signs 8 1 0x21b6b184b274b47242717480713280314031 box5498_6_gram55_run8_eq (box5498_6_gram55_run16_eq))

def box5498_6_gram55 : Tree 12 := .close 17 0x21b6b184b274b47242717480713280314031432142b87285b2838062863275404210
private theorem box5498_6_gram55_checked : box5498_6_gram55.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram54_left = true :=
  Tree.checkToFrom_close_eq box5498_6_gram55_run (by decide +kernel)

private def box5498_6_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram54_right.bind (run row5498Orientation.signs 7 0x2163618286328231832181628632))).map Grid.toRows)
private def box5498_6_gram56_run0 : Option (Grid 12) := box5498_6_gram56_run0Rows.map Grid.ofRows
private theorem box5498_6_gram56_run0_eq : (box5498_6_gram54_right.bind (run row5498Orientation.signs 7 0x2163618286328231832181628632)) = box5498_6_gram56_run0 := by decide +kernel

private theorem box5498_6_gram56_run : box5498_6_gram54_right.bind (run row5498Orientation.signs 7 0x2163618286328231832181628632) = box5498_6_gram56_run0 :=
  box5498_6_gram56_run0_eq

def box5498_6_gram56 : Tree 12 := .close 7 0x2163618286328231832181628632
private theorem box5498_6_gram56_checked : box5498_6_gram56.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram54_right = true :=
  Tree.checkToFrom_close_eq box5498_6_gram56_run (by decide +kernel)

def box5498_6_gram54 : Tree 12 := .split 20 0x72314031321074835062603243812130321065828162863221303210213032102130321021303210 2 8 (-136507749586644) box5498_6_gram55 box5498_6_gram56
private theorem box5498_6_gram54_checked : box5498_6_gram54.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram50_right = true :=
  Tree.checkToFrom_split_eq box5498_6_gram54_run box5498_6_gram54_left_eq box5498_6_gram54_right_eq box5498_6_gram55_checked box5498_6_gram56_checked

def box5498_6_gram50 : Tree 12 := .split 0 0x0 2 3 (81195570124292) box5498_6_gram51 box5498_6_gram54
private theorem box5498_6_gram50_checked : box5498_6_gram50.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram38_right = true :=
  Tree.checkToFrom_split_eq box5498_6_gram50_run box5498_6_gram50_left_eq box5498_6_gram50_right_eq box5498_6_gram51_checked box5498_6_gram54_checked

def box5498_6_gram38 : Tree 12 := .split 1 0x7183 2 8 (-159796477886777) box5498_6_gram39 box5498_6_gram50
private theorem box5498_6_gram38_checked : box5498_6_gram38.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram37_left = true :=
  Tree.checkToFrom_split_eq box5498_6_gram38_run box5498_6_gram38_left_eq box5498_6_gram38_right_eq box5498_6_gram39_checked box5498_6_gram50_checked

private def box5498_6_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram37_right.bind (run row5498Orientation.signs 8 0x321021b6b184b4707483403143104387b083b0627481803140314387b28371838163))).map Grid.toRows)
private def box5498_6_gram57_run0 : Option (Grid 12) := box5498_6_gram57_run0Rows.map Grid.ofRows
private theorem box5498_6_gram57_run0_eq : (box5498_6_gram37_right.bind (run row5498Orientation.signs 8 0x321021b6b184b4707483403143104387b083b0627481803140314387b28371838163)) = box5498_6_gram57_run0 := by decide +kernel

private def box5498_6_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram57_run0.bind (run row5498Orientation.signs 8 0x321021b6b184b4707483403143104387b083))).map Grid.toRows)
private def box5498_6_gram57_run8 : Option (Grid 12) := box5498_6_gram57_run8Rows.map Grid.ofRows
private theorem box5498_6_gram57_run8_eq : (box5498_6_gram57_run0.bind (run row5498Orientation.signs 8 0x321021b6b184b4707483403143104387b083)) = box5498_6_gram57_run8 := by decide +kernel

private def box5498_6_gram57_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram57_run8.bind (run row5498Orientation.signs 1 0x3210))).map Grid.toRows)
private def box5498_6_gram57_run16 : Option (Grid 12) := box5498_6_gram57_run16Rows.map Grid.ofRows
private theorem box5498_6_gram57_run16_eq : (box5498_6_gram57_run8.bind (run row5498Orientation.signs 1 0x3210)) = box5498_6_gram57_run16 := by decide +kernel

private theorem box5498_6_gram57_run : box5498_6_gram37_right.bind (run row5498Orientation.signs 17 0x321021b6b184b4707483403143104387b083b0627481803140314387b28371838163) = box5498_6_gram57_run16 :=
  run_from_eq row5498Orientation.signs 8 9 0x321021b6b184b4707483403143104387b083b0627481803140314387b28371838163 box5498_6_gram57_run0_eq (run_from_eq row5498Orientation.signs 8 1 0x321021b6b184b4707483403143104387b083 box5498_6_gram57_run8_eq (box5498_6_gram57_run16_eq))

def box5498_6_gram57 : Tree 12 := .close 17 0x321021b6b184b4707483403143104387b083b0627481803140314387b28371838163
private theorem box5498_6_gram57_checked : box5498_6_gram57.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram37_right = true :=
  Tree.checkToFrom_close_eq box5498_6_gram57_run (by decide +kernel)

def box5498_6_gram37 : Tree 12 := .split 0 0x0 3 8 (159796477886776) box5498_6_gram38 box5498_6_gram57
private theorem box5498_6_gram37_checked : box5498_6_gram37.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box5498_6_gram37_run box5498_6_gram37_left_eq box5498_6_gram37_right_eq box5498_6_gram38_checked box5498_6_gram57_checked

def box5498_6_gram1 : Tree 12 := .split 8 0x60323261213032107263326121303210 3 8 (113219021286510) box5498_6_gram2 box5498_6_gram37
private theorem box5498_6_gram1_checked : box5498_6_gram1.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box5498_6_gram1_run box5498_6_gram1_left_eq box5498_6_gram1_right_eq box5498_6_gram2_checked box5498_6_gram37_checked

private def box5498_6_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram0_right.bind (run row5498Orientation.signs 8 0x603232102130321072633261213032103261213032103261213032104285326121303210))).map Grid.toRows)
private def box5498_6_gram58_run0 : Option (Grid 12) := box5498_6_gram58_run0Rows.map Grid.ofRows
private theorem box5498_6_gram58_run0_eq : (box5498_6_gram0_right.bind (run row5498Orientation.signs 8 0x603232102130321072633261213032103261213032103261213032104285326121303210)) = box5498_6_gram58_run0 := by decide +kernel

private def box5498_6_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram58_run0.bind (run row5498Orientation.signs 8 0x6032321021303210726332612130321032612130))).map Grid.toRows)
private def box5498_6_gram58_run8 : Option (Grid 12) := box5498_6_gram58_run8Rows.map Grid.ofRows
private theorem box5498_6_gram58_run8_eq : (box5498_6_gram58_run0.bind (run row5498Orientation.signs 8 0x6032321021303210726332612130321032612130)) = box5498_6_gram58_run8 := by decide +kernel

private def box5498_6_gram58_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram58_run8.bind (run row5498Orientation.signs 2 0x60323210))).map Grid.toRows)
private def box5498_6_gram58_run16 : Option (Grid 12) := box5498_6_gram58_run16Rows.map Grid.ofRows
private theorem box5498_6_gram58_run16_eq : (box5498_6_gram58_run8.bind (run row5498Orientation.signs 2 0x60323210)) = box5498_6_gram58_run16 := by decide +kernel

private theorem box5498_6_gram58_run : box5498_6_gram0_right.bind (run row5498Orientation.signs 18 0x603232102130321072633261213032103261213032103261213032104285326121303210) = box5498_6_gram58_run16 :=
  run_from_eq row5498Orientation.signs 8 10 0x603232102130321072633261213032103261213032103261213032104285326121303210 box5498_6_gram58_run0_eq (run_from_eq row5498Orientation.signs 8 2 0x6032321021303210726332612130321032612130 box5498_6_gram58_run8_eq (box5498_6_gram58_run16_eq))

private def box5498_6_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram58_run16 0 0 3 8 (113219021286510) false).map Grid.toRows)
private def box5498_6_gram58_left : Option (Grid 12) := box5498_6_gram58_leftRows.map Grid.ofRows
private theorem box5498_6_gram58_left_eq : splitChild? row5498Orientation.signs box5498_6_gram58_run16 0 0 3 8 (113219021286510) false = box5498_6_gram58_left := by decide +kernel

private def box5498_6_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram58_run16 0 0 3 8 (113219021286510) true).map Grid.toRows)
private def box5498_6_gram58_right : Option (Grid 12) := box5498_6_gram58_rightRows.map Grid.ofRows
private theorem box5498_6_gram58_right_eq : splitChild? row5498Orientation.signs box5498_6_gram58_run16 0 0 3 8 (113219021286510) true = box5498_6_gram58_right := by decide +kernel

private theorem box5498_6_gram59_run : box5498_6_gram58_left.bind (run row5498Orientation.signs 0 0x0) = box5498_6_gram58_left :=
  run_from_zero row5498Orientation.signs 0 box5498_6_gram58_left

private def box5498_6_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram58_left 0 0 2 8 (-66641564686245) false).map Grid.toRows)
private def box5498_6_gram59_left : Option (Grid 12) := box5498_6_gram59_leftRows.map Grid.ofRows
private theorem box5498_6_gram59_left_eq : splitChild? row5498Orientation.signs box5498_6_gram58_left 0 0 2 8 (-66641564686245) false = box5498_6_gram59_left := by decide +kernel

private def box5498_6_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram58_left 0 0 2 8 (-66641564686245) true).map Grid.toRows)
private def box5498_6_gram59_right : Option (Grid 12) := box5498_6_gram59_rightRows.map Grid.ofRows
private theorem box5498_6_gram59_right_eq : splitChild? row5498Orientation.signs box5498_6_gram58_left 0 0 2 8 (-66641564686245) true = box5498_6_gram59_right := by decide +kernel

private def box5498_6_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram59_left.bind (run row5498Orientation.signs 5 0x42104031438180628132))).map Grid.toRows)
private def box5498_6_gram60_run0 : Option (Grid 12) := box5498_6_gram60_run0Rows.map Grid.ofRows
private theorem box5498_6_gram60_run0_eq : (box5498_6_gram59_left.bind (run row5498Orientation.signs 5 0x42104031438180628132)) = box5498_6_gram60_run0 := by decide +kernel

private theorem box5498_6_gram60_run : box5498_6_gram59_left.bind (run row5498Orientation.signs 5 0x42104031438180628132) = box5498_6_gram60_run0 :=
  box5498_6_gram60_run0_eq

private def box5498_6_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram60_run0 0 0 3 8 (66641564686244) false).map Grid.toRows)
private def box5498_6_gram60_left : Option (Grid 12) := box5498_6_gram60_leftRows.map Grid.ofRows
private theorem box5498_6_gram60_left_eq : splitChild? row5498Orientation.signs box5498_6_gram60_run0 0 0 3 8 (66641564686244) false = box5498_6_gram60_left := by decide +kernel

private def box5498_6_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram60_run0 0 0 3 8 (66641564686244) true).map Grid.toRows)
private def box5498_6_gram60_right : Option (Grid 12) := box5498_6_gram60_rightRows.map Grid.ofRows
private theorem box5498_6_gram60_right_eq : splitChild? row5498Orientation.signs box5498_6_gram60_run0 0 0 3 8 (66641564686244) true = box5498_6_gram60_right := by decide +kernel

private def box5498_6_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram60_left.bind (run row5498Orientation.signs 8 0x713232613241723132802130728575a474834283718380628632813261324321328080734381))).map Grid.toRows)
private def box5498_6_gram61_run0 : Option (Grid 12) := box5498_6_gram61_run0Rows.map Grid.ofRows
private theorem box5498_6_gram61_run0_eq : (box5498_6_gram60_left.bind (run row5498Orientation.signs 8 0x713232613241723132802130728575a474834283718380628632813261324321328080734381)) = box5498_6_gram61_run0 := by decide +kernel

private def box5498_6_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram61_run0.bind (run row5498Orientation.signs 8 0x713232613241723132802130728575a4748342837183))).map Grid.toRows)
private def box5498_6_gram61_run8 : Option (Grid 12) := box5498_6_gram61_run8Rows.map Grid.ofRows
private theorem box5498_6_gram61_run8_eq : (box5498_6_gram61_run0.bind (run row5498Orientation.signs 8 0x713232613241723132802130728575a4748342837183)) = box5498_6_gram61_run8 := by decide +kernel

private def box5498_6_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram61_run8.bind (run row5498Orientation.signs 3 0x713232613241))).map Grid.toRows)
private def box5498_6_gram61_run16 : Option (Grid 12) := box5498_6_gram61_run16Rows.map Grid.ofRows
private theorem box5498_6_gram61_run16_eq : (box5498_6_gram61_run8.bind (run row5498Orientation.signs 3 0x713232613241)) = box5498_6_gram61_run16 := by decide +kernel

private theorem box5498_6_gram61_run : box5498_6_gram60_left.bind (run row5498Orientation.signs 19 0x713232613241723132802130728575a474834283718380628632813261324321328080734381) = box5498_6_gram61_run16 :=
  run_from_eq row5498Orientation.signs 8 11 0x713232613241723132802130728575a474834283718380628632813261324321328080734381 box5498_6_gram61_run0_eq (run_from_eq row5498Orientation.signs 8 3 0x713232613241723132802130728575a4748342837183 box5498_6_gram61_run8_eq (box5498_6_gram61_run16_eq))

def box5498_6_gram61 : Tree 12 := .close 19 0x713232613241723132802130728575a474834283718380628632813261324321328080734381
private theorem box5498_6_gram61_checked : box5498_6_gram61.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram60_left = true :=
  Tree.checkToFrom_close_eq box5498_6_gram61_run (by decide +kernel)

private def box5498_6_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram60_right.bind (run row5498Orientation.signs 1 0x8132))).map Grid.toRows)
private def box5498_6_gram62_run0 : Option (Grid 12) := box5498_6_gram62_run0Rows.map Grid.ofRows
private theorem box5498_6_gram62_run0_eq : (box5498_6_gram60_right.bind (run row5498Orientation.signs 1 0x8132)) = box5498_6_gram62_run0 := by decide +kernel

private theorem box5498_6_gram62_run : box5498_6_gram60_right.bind (run row5498Orientation.signs 1 0x8132) = box5498_6_gram62_run0 :=
  box5498_6_gram62_run0_eq

private def box5498_6_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram62_run0 0 0 2 3 (81195570124292) false).map Grid.toRows)
private def box5498_6_gram62_left : Option (Grid 12) := box5498_6_gram62_leftRows.map Grid.ofRows
private theorem box5498_6_gram62_left_eq : splitChild? row5498Orientation.signs box5498_6_gram62_run0 0 0 2 3 (81195570124292) false = box5498_6_gram62_left := by decide +kernel

private def box5498_6_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram62_run0 0 0 2 3 (81195570124292) true).map Grid.toRows)
private def box5498_6_gram62_right : Option (Grid 12) := box5498_6_gram62_rightRows.map Grid.ofRows
private theorem box5498_6_gram62_right_eq : splitChild? row5498Orientation.signs box5498_6_gram62_run0 0 0 2 3 (81195570124292) true = box5498_6_gram62_right := by decide +kernel

private def box5498_6_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram62_left.bind (run row5498Orientation.signs 8 0x2087728575a4728370838073806286328231723183212130))).map Grid.toRows)
private def box5498_6_gram63_run0 : Option (Grid 12) := box5498_6_gram63_run0Rows.map Grid.ofRows
private theorem box5498_6_gram63_run0_eq : (box5498_6_gram62_left.bind (run row5498Orientation.signs 8 0x2087728575a4728370838073806286328231723183212130)) = box5498_6_gram63_run0 := by decide +kernel

private def box5498_6_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram63_run0.bind (run row5498Orientation.signs 4 0x2087728575a47283))).map Grid.toRows)
private def box5498_6_gram63_run8 : Option (Grid 12) := box5498_6_gram63_run8Rows.map Grid.ofRows
private theorem box5498_6_gram63_run8_eq : (box5498_6_gram63_run0.bind (run row5498Orientation.signs 4 0x2087728575a47283)) = box5498_6_gram63_run8 := by decide +kernel

private theorem box5498_6_gram63_run : box5498_6_gram62_left.bind (run row5498Orientation.signs 12 0x2087728575a4728370838073806286328231723183212130) = box5498_6_gram63_run8 :=
  run_from_eq row5498Orientation.signs 8 4 0x2087728575a4728370838073806286328231723183212130 box5498_6_gram63_run0_eq (box5498_6_gram63_run8_eq)

def box5498_6_gram63 : Tree 12 := .close 12 0x2087728575a4728370838073806286328231723183212130
private theorem box5498_6_gram63_checked : box5498_6_gram63.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram62_left = true :=
  Tree.checkToFrom_close_eq box5498_6_gram63_run (by decide +kernel)

private def box5498_6_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram62_right.bind (run row5498Orientation.signs 5 0x31828132823183212130))).map Grid.toRows)
private def box5498_6_gram64_run0 : Option (Grid 12) := box5498_6_gram64_run0Rows.map Grid.ofRows
private theorem box5498_6_gram64_run0_eq : (box5498_6_gram62_right.bind (run row5498Orientation.signs 5 0x31828132823183212130)) = box5498_6_gram64_run0 := by decide +kernel

private theorem box5498_6_gram64_run : box5498_6_gram62_right.bind (run row5498Orientation.signs 5 0x31828132823183212130) = box5498_6_gram64_run0 :=
  box5498_6_gram64_run0_eq

def box5498_6_gram64 : Tree 12 := .close 5 0x31828132823183212130
private theorem box5498_6_gram64_checked : box5498_6_gram64.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram62_right = true :=
  Tree.checkToFrom_close_eq box5498_6_gram64_run (by decide +kernel)

def box5498_6_gram62 : Tree 12 := .split 1 0x8132 2 3 (81195570124292) box5498_6_gram63 box5498_6_gram64
private theorem box5498_6_gram62_checked : box5498_6_gram62.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram60_right = true :=
  Tree.checkToFrom_split_eq box5498_6_gram62_run box5498_6_gram62_left_eq box5498_6_gram62_right_eq box5498_6_gram63_checked box5498_6_gram64_checked

def box5498_6_gram60 : Tree 12 := .split 5 0x42104031438180628132 3 8 (66641564686244) box5498_6_gram61 box5498_6_gram62
private theorem box5498_6_gram60_checked : box5498_6_gram60.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram59_left = true :=
  Tree.checkToFrom_split_eq box5498_6_gram60_run box5498_6_gram60_left_eq box5498_6_gram60_right_eq box5498_6_gram61_checked box5498_6_gram62_checked

private def box5498_6_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram59_right.bind (run row5498Orientation.signs 8 0x217321637182324172314283718343818321728542858132))).map Grid.toRows)
private def box5498_6_gram65_run0 : Option (Grid 12) := box5498_6_gram65_run0Rows.map Grid.ofRows
private theorem box5498_6_gram65_run0_eq : (box5498_6_gram59_right.bind (run row5498Orientation.signs 8 0x217321637182324172314283718343818321728542858132)) = box5498_6_gram65_run0 := by decide +kernel

private def box5498_6_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram65_run0.bind (run row5498Orientation.signs 4 0x2173216371823241))).map Grid.toRows)
private def box5498_6_gram65_run8 : Option (Grid 12) := box5498_6_gram65_run8Rows.map Grid.ofRows
private theorem box5498_6_gram65_run8_eq : (box5498_6_gram65_run0.bind (run row5498Orientation.signs 4 0x2173216371823241)) = box5498_6_gram65_run8 := by decide +kernel

private theorem box5498_6_gram65_run : box5498_6_gram59_right.bind (run row5498Orientation.signs 12 0x217321637182324172314283718343818321728542858132) = box5498_6_gram65_run8 :=
  run_from_eq row5498Orientation.signs 8 4 0x217321637182324172314283718343818321728542858132 box5498_6_gram65_run0_eq (box5498_6_gram65_run8_eq)

def box5498_6_gram65 : Tree 12 := .close 12 0x217321637182324172314283718343818321728542858132
private theorem box5498_6_gram65_checked : box5498_6_gram65.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram59_right = true :=
  Tree.checkToFrom_close_eq box5498_6_gram65_run (by decide +kernel)

def box5498_6_gram59 : Tree 12 := .split 0 0x0 2 8 (-66641564686245) box5498_6_gram60 box5498_6_gram65
private theorem box5498_6_gram59_checked : box5498_6_gram59.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram58_left = true :=
  Tree.checkToFrom_split_eq box5498_6_gram59_run box5498_6_gram59_left_eq box5498_6_gram59_right_eq box5498_6_gram60_checked box5498_6_gram65_checked

private def box5498_6_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram58_right.bind (run row5498Orientation.signs 1 0x8673))).map Grid.toRows)
private def box5498_6_gram66_run0 : Option (Grid 12) := box5498_6_gram66_run0Rows.map Grid.ofRows
private theorem box5498_6_gram66_run0_eq : (box5498_6_gram58_right.bind (run row5498Orientation.signs 1 0x8673)) = box5498_6_gram66_run0 := by decide +kernel

private theorem box5498_6_gram66_run : box5498_6_gram58_right.bind (run row5498Orientation.signs 1 0x8673) = box5498_6_gram66_run0 :=
  box5498_6_gram66_run0_eq

private def box5498_6_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram66_run0 0 0 2 8 (-66641564686245) false).map Grid.toRows)
private def box5498_6_gram66_left : Option (Grid 12) := box5498_6_gram66_leftRows.map Grid.ofRows
private theorem box5498_6_gram66_left_eq : splitChild? row5498Orientation.signs box5498_6_gram66_run0 0 0 2 8 (-66641564686245) false = box5498_6_gram66_left := by decide +kernel

private def box5498_6_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram66_run0 0 0 2 8 (-66641564686245) true).map Grid.toRows)
private def box5498_6_gram66_right : Option (Grid 12) := box5498_6_gram66_rightRows.map Grid.ofRows
private theorem box5498_6_gram66_right_eq : splitChild? row5498Orientation.signs box5498_6_gram66_run0 0 0 2 8 (-66641564686245) true = box5498_6_gram66_right := by decide +kernel

private def box5498_6_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram66_left.bind (run row5498Orientation.signs 2 0x72858162))).map Grid.toRows)
private def box5498_6_gram67_run0 : Option (Grid 12) := box5498_6_gram67_run0Rows.map Grid.ofRows
private theorem box5498_6_gram67_run0_eq : (box5498_6_gram66_left.bind (run row5498Orientation.signs 2 0x72858162)) = box5498_6_gram67_run0 := by decide +kernel

private theorem box5498_6_gram67_run : box5498_6_gram66_left.bind (run row5498Orientation.signs 2 0x72858162) = box5498_6_gram67_run0 :=
  box5498_6_gram67_run0_eq

private def box5498_6_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram67_run0 0 0 3 8 (159796477886776) false).map Grid.toRows)
private def box5498_6_gram67_left : Option (Grid 12) := box5498_6_gram67_leftRows.map Grid.ofRows
private theorem box5498_6_gram67_left_eq : splitChild? row5498Orientation.signs box5498_6_gram67_run0 0 0 3 8 (159796477886776) false = box5498_6_gram67_left := by decide +kernel

private def box5498_6_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram67_run0 0 0 3 8 (159796477886776) true).map Grid.toRows)
private def box5498_6_gram67_right : Option (Grid 12) := box5498_6_gram67_rightRows.map Grid.ofRows
private theorem box5498_6_gram67_right_eq : splitChild? row5498Orientation.signs box5498_6_gram67_run0 0 0 3 8 (159796477886776) true = box5498_6_gram67_right := by decide +kernel

private theorem box5498_6_gram68_run : box5498_6_gram67_left.bind (run row5498Orientation.signs 0 0x0) = box5498_6_gram67_left :=
  run_from_zero row5498Orientation.signs 0 box5498_6_gram67_left

private def box5498_6_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram67_left 0 0 2 3 (81195570124292) false).map Grid.toRows)
private def box5498_6_gram68_left : Option (Grid 12) := box5498_6_gram68_leftRows.map Grid.ofRows
private theorem box5498_6_gram68_left_eq : splitChild? row5498Orientation.signs box5498_6_gram67_left 0 0 2 3 (81195570124292) false = box5498_6_gram68_left := by decide +kernel

private def box5498_6_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_6_gram67_left 0 0 2 3 (81195570124292) true).map Grid.toRows)
private def box5498_6_gram68_right : Option (Grid 12) := box5498_6_gram68_rightRows.map Grid.ofRows
private theorem box5498_6_gram68_right_eq : splitChild? row5498Orientation.signs box5498_6_gram67_left 0 0 2 3 (81195570124292) true = box5498_6_gram68_right := by decide +kernel

private def box5498_6_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram68_left.bind (run row5498Orientation.signs 6 0x832121303287813272312130))).map Grid.toRows)
private def box5498_6_gram69_run0 : Option (Grid 12) := box5498_6_gram69_run0Rows.map Grid.ofRows
private theorem box5498_6_gram69_run0_eq : (box5498_6_gram68_left.bind (run row5498Orientation.signs 6 0x832121303287813272312130)) = box5498_6_gram69_run0 := by decide +kernel

private theorem box5498_6_gram69_run : box5498_6_gram68_left.bind (run row5498Orientation.signs 6 0x832121303287813272312130) = box5498_6_gram69_run0 :=
  box5498_6_gram69_run0_eq

def box5498_6_gram69 : Tree 12 := .close 6 0x832121303287813272312130
private theorem box5498_6_gram69_checked : box5498_6_gram69.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram68_left = true :=
  Tree.checkToFrom_close_eq box5498_6_gram69_run (by decide +kernel)

private def box5498_6_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram68_right.bind (run row5498Orientation.signs 8 0x80328231803183212130321081628062863286212130))).map Grid.toRows)
private def box5498_6_gram70_run0 : Option (Grid 12) := box5498_6_gram70_run0Rows.map Grid.ofRows
private theorem box5498_6_gram70_run0_eq : (box5498_6_gram68_right.bind (run row5498Orientation.signs 8 0x80328231803183212130321081628062863286212130)) = box5498_6_gram70_run0 := by decide +kernel

private def box5498_6_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram70_run0.bind (run row5498Orientation.signs 3 0x803282318031))).map Grid.toRows)
private def box5498_6_gram70_run8 : Option (Grid 12) := box5498_6_gram70_run8Rows.map Grid.ofRows
private theorem box5498_6_gram70_run8_eq : (box5498_6_gram70_run0.bind (run row5498Orientation.signs 3 0x803282318031)) = box5498_6_gram70_run8 := by decide +kernel

private theorem box5498_6_gram70_run : box5498_6_gram68_right.bind (run row5498Orientation.signs 11 0x80328231803183212130321081628062863286212130) = box5498_6_gram70_run8 :=
  run_from_eq row5498Orientation.signs 8 3 0x80328231803183212130321081628062863286212130 box5498_6_gram70_run0_eq (box5498_6_gram70_run8_eq)

def box5498_6_gram70 : Tree 12 := .close 11 0x80328231803183212130321081628062863286212130
private theorem box5498_6_gram70_checked : box5498_6_gram70.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram68_right = true :=
  Tree.checkToFrom_close_eq box5498_6_gram70_run (by decide +kernel)

def box5498_6_gram68 : Tree 12 := .split 0 0x0 2 3 (81195570124292) box5498_6_gram69 box5498_6_gram70
private theorem box5498_6_gram68_checked : box5498_6_gram68.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram67_left = true :=
  Tree.checkToFrom_split_eq box5498_6_gram68_run box5498_6_gram68_left_eq box5498_6_gram68_right_eq box5498_6_gram69_checked box5498_6_gram70_checked

private def box5498_6_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram67_right.bind (run row5498Orientation.signs 8 0x321021b6b184b274427172617480b47042107184b063816280627481863180314031b3874387718381628631))).map Grid.toRows)
private def box5498_6_gram71_run0 : Option (Grid 12) := box5498_6_gram71_run0Rows.map Grid.ofRows
private theorem box5498_6_gram71_run0_eq : (box5498_6_gram67_right.bind (run row5498Orientation.signs 8 0x321021b6b184b274427172617480b47042107184b063816280627481863180314031b3874387718381628631)) = box5498_6_gram71_run0 := by decide +kernel

private def box5498_6_gram71_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram71_run0.bind (run row5498Orientation.signs 8 0x321021b6b184b274427172617480b47042107184b063816280627481))).map Grid.toRows)
private def box5498_6_gram71_run8 : Option (Grid 12) := box5498_6_gram71_run8Rows.map Grid.ofRows
private theorem box5498_6_gram71_run8_eq : (box5498_6_gram71_run0.bind (run row5498Orientation.signs 8 0x321021b6b184b274427172617480b47042107184b063816280627481)) = box5498_6_gram71_run8 := by decide +kernel

private def box5498_6_gram71_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram71_run8.bind (run row5498Orientation.signs 6 0x321021b6b184b27442717261))).map Grid.toRows)
private def box5498_6_gram71_run16 : Option (Grid 12) := box5498_6_gram71_run16Rows.map Grid.ofRows
private theorem box5498_6_gram71_run16_eq : (box5498_6_gram71_run8.bind (run row5498Orientation.signs 6 0x321021b6b184b27442717261)) = box5498_6_gram71_run16 := by decide +kernel

private theorem box5498_6_gram71_run : box5498_6_gram67_right.bind (run row5498Orientation.signs 22 0x321021b6b184b274427172617480b47042107184b063816280627481863180314031b3874387718381628631) = box5498_6_gram71_run16 :=
  run_from_eq row5498Orientation.signs 8 14 0x321021b6b184b274427172617480b47042107184b063816280627481863180314031b3874387718381628631 box5498_6_gram71_run0_eq (run_from_eq row5498Orientation.signs 8 6 0x321021b6b184b274427172617480b47042107184b063816280627481 box5498_6_gram71_run8_eq (box5498_6_gram71_run16_eq))

def box5498_6_gram71 : Tree 12 := .close 22 0x321021b6b184b274427172617480b47042107184b063816280627481863180314031b3874387718381628631
private theorem box5498_6_gram71_checked : box5498_6_gram71.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram67_right = true :=
  Tree.checkToFrom_close_eq box5498_6_gram71_run (by decide +kernel)

def box5498_6_gram67 : Tree 12 := .split 2 0x72858162 3 8 (159796477886776) box5498_6_gram68 box5498_6_gram71
private theorem box5498_6_gram67_checked : box5498_6_gram67.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram66_left = true :=
  Tree.checkToFrom_split_eq box5498_6_gram67_run box5498_6_gram67_left_eq box5498_6_gram67_right_eq box5498_6_gram68_checked box5498_6_gram71_checked

private def box5498_6_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram66_right.bind (run row5498Orientation.signs 8 0x832121303210218383628132862183218362816286328621))).map Grid.toRows)
private def box5498_6_gram72_run0 : Option (Grid 12) := box5498_6_gram72_run0Rows.map Grid.ofRows
private theorem box5498_6_gram72_run0_eq : (box5498_6_gram66_right.bind (run row5498Orientation.signs 8 0x832121303210218383628132862183218362816286328621)) = box5498_6_gram72_run0 := by decide +kernel

private def box5498_6_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_6_gram72_run0.bind (run row5498Orientation.signs 4 0x8321213032102183))).map Grid.toRows)
private def box5498_6_gram72_run8 : Option (Grid 12) := box5498_6_gram72_run8Rows.map Grid.ofRows
private theorem box5498_6_gram72_run8_eq : (box5498_6_gram72_run0.bind (run row5498Orientation.signs 4 0x8321213032102183)) = box5498_6_gram72_run8 := by decide +kernel

private theorem box5498_6_gram72_run : box5498_6_gram66_right.bind (run row5498Orientation.signs 12 0x832121303210218383628132862183218362816286328621) = box5498_6_gram72_run8 :=
  run_from_eq row5498Orientation.signs 8 4 0x832121303210218383628132862183218362816286328621 box5498_6_gram72_run0_eq (box5498_6_gram72_run8_eq)

def box5498_6_gram72 : Tree 12 := .close 12 0x832121303210218383628132862183218362816286328621
private theorem box5498_6_gram72_checked : box5498_6_gram72.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram66_right = true :=
  Tree.checkToFrom_close_eq box5498_6_gram72_run (by decide +kernel)

def box5498_6_gram66 : Tree 12 := .split 1 0x8673 2 8 (-66641564686245) box5498_6_gram67 box5498_6_gram72
private theorem box5498_6_gram66_checked : box5498_6_gram66.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram58_right = true :=
  Tree.checkToFrom_split_eq box5498_6_gram66_run box5498_6_gram66_left_eq box5498_6_gram66_right_eq box5498_6_gram67_checked box5498_6_gram72_checked

def box5498_6_gram58 : Tree 12 := .split 18 0x603232102130321072633261213032103261213032103261213032104285326121303210 3 8 (113219021286510) box5498_6_gram59 box5498_6_gram66
private theorem box5498_6_gram58_checked : box5498_6_gram58.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box5498_6_gram58_run box5498_6_gram58_left_eq box5498_6_gram58_right_eq box5498_6_gram59_checked box5498_6_gram66_checked

def box5498_6_gram0 : Tree 12 := .split 9 0xb163716332612130b37676b33261b376b495 2 8 (-113219021286511) box5498_6_gram1 box5498_6_gram58
private theorem box5498_6_gram0_checked : box5498_6_gram0.checkToFrom row5498Orientation.signs (fun _ => false) box5498_6_start = true :=
  Tree.checkToFrom_split_eq box5498_6_gram0_run box5498_6_gram0_left_eq box5498_6_gram0_right_eq box5498_6_gram1_checked box5498_6_gram58_checked

def box5498_6 : CoherenceTree 12 := .box box5498_6_gram0

theorem box5498_6_checked : box5498_6.withAngles row5498Pattern row5498Orientation.signs row5498Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5498Pattern) (s := row5498Orientation.signs) (cuts := row5498Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box5498_6_gram0)
    box5498_6_start_eq box5498_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
