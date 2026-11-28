module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26369 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26369_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26369Pattern row26369Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box26369_3_start : Option (Grid 12) := box26369_3_startRows.map Grid.ofRows
private theorem box26369_3_start_eq : (some (angleStart row26369Pattern row26369Cuts (204896190859312, 205265626766245))) = box26369_3_start := by decide +kernel

private def box26369_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_3_start.bind (run row26369Orientation.signs 11 0x7395759885a775988593549391539043a8b285312160))).map Grid.toRows)
private def box26369_3_gram0_run0 : Option (Grid 12) := box26369_3_gram0_run0Rows.map Grid.ofRows
private theorem box26369_3_gram0_run0_eq : (box26369_3_start.bind (run row26369Orientation.signs 11 0x7395759885a775988593549391539043a8b285312160)) = box26369_3_gram0_run0 := by decide +kernel

private theorem box26369_3_gram0_run : box26369_3_start.bind (run row26369Orientation.signs 11 0x7395759885a775988593549391539043a8b285312160) = box26369_3_gram0_run0 :=
  box26369_3_gram0_run0_eq

private def box26369_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_3_gram0_run0 0 0 0 7 (111046945961443) false).map Grid.toRows)
private def box26369_3_gram0_left : Option (Grid 12) := box26369_3_gram0_leftRows.map Grid.ofRows
private theorem box26369_3_gram0_left_eq : splitChild? row26369Orientation.signs box26369_3_gram0_run0 0 0 0 7 (111046945961443) false = box26369_3_gram0_left := by decide +kernel

private def box26369_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_3_gram0_run0 0 0 0 7 (111046945961443) true).map Grid.toRows)
private def box26369_3_gram0_right : Option (Grid 12) := box26369_3_gram0_rightRows.map Grid.ofRows
private theorem box26369_3_gram0_right_eq : splitChild? row26369Orientation.signs box26369_3_gram0_run0 0 0 0 7 (111046945961443) true = box26369_3_gram0_right := by decide +kernel

private theorem box26369_3_gram1_run : box26369_3_gram0_left.bind (run row26369Orientation.signs 0 0x0) = box26369_3_gram0_left :=
  run_from_zero row26369Orientation.signs 0 box26369_3_gram0_left

private def box26369_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_3_gram0_left 0 0 4 7 (-111046945961444) false).map Grid.toRows)
private def box26369_3_gram1_left : Option (Grid 12) := box26369_3_gram1_leftRows.map Grid.ofRows
private theorem box26369_3_gram1_left_eq : splitChild? row26369Orientation.signs box26369_3_gram0_left 0 0 4 7 (-111046945961444) false = box26369_3_gram1_left := by decide +kernel

private def box26369_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_3_gram0_left 0 0 4 7 (-111046945961444) true).map Grid.toRows)
private def box26369_3_gram1_right : Option (Grid 12) := box26369_3_gram1_rightRows.map Grid.ofRows
private theorem box26369_3_gram1_right_eq : splitChild? row26369Orientation.signs box26369_3_gram0_left 0 0 4 7 (-111046945961444) true = box26369_3_gram1_right := by decide +kernel

private def box26369_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_3_gram1_left.bind (run row26369Orientation.signs 2 0x71947340))).map Grid.toRows)
private def box26369_3_gram2_run0 : Option (Grid 12) := box26369_3_gram2_run0Rows.map Grid.ofRows
private theorem box26369_3_gram2_run0_eq : (box26369_3_gram1_left.bind (run row26369Orientation.signs 2 0x71947340)) = box26369_3_gram2_run0 := by decide +kernel

private theorem box26369_3_gram2_run : box26369_3_gram1_left.bind (run row26369Orientation.signs 2 0x71947340) = box26369_3_gram2_run0 :=
  box26369_3_gram2_run0_eq

private def box26369_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_3_gram2_run0 0 0 0 7 (63937605559042) false).map Grid.toRows)
private def box26369_3_gram2_left : Option (Grid 12) := box26369_3_gram2_leftRows.map Grid.ofRows
private theorem box26369_3_gram2_left_eq : splitChild? row26369Orientation.signs box26369_3_gram2_run0 0 0 0 7 (63937605559042) false = box26369_3_gram2_left := by decide +kernel

private def box26369_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_3_gram2_run0 0 0 0 7 (63937605559042) true).map Grid.toRows)
private def box26369_3_gram2_right : Option (Grid 12) := box26369_3_gram2_rightRows.map Grid.ofRows
private theorem box26369_3_gram2_right_eq : splitChild? row26369Orientation.signs box26369_3_gram2_run0 0 0 0 7 (63937605559042) true = box26369_3_gram2_right := by decide +kernel

private def box26369_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_3_gram2_left.bind (run row26369Orientation.signs 6 0x759375417340714074307130))).map Grid.toRows)
private def box26369_3_gram3_run0 : Option (Grid 12) := box26369_3_gram3_run0Rows.map Grid.ofRows
private theorem box26369_3_gram3_run0_eq : (box26369_3_gram2_left.bind (run row26369Orientation.signs 6 0x759375417340714074307130)) = box26369_3_gram3_run0 := by decide +kernel

private theorem box26369_3_gram3_run : box26369_3_gram2_left.bind (run row26369Orientation.signs 6 0x759375417340714074307130) = box26369_3_gram3_run0 :=
  box26369_3_gram3_run0_eq

def box26369_3_gram3 : Tree 12 := .close 6 0x759375417340714074307130
private theorem box26369_3_gram3_checked : box26369_3_gram3.checkToFrom row26369Orientation.signs (fun _ => false) box26369_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box26369_3_gram3_run (by decide +kernel)

private def box26369_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_3_gram2_right.bind (run row26369Orientation.signs 1 0x9072))).map Grid.toRows)
private def box26369_3_gram4_run0 : Option (Grid 12) := box26369_3_gram4_run0Rows.map Grid.ofRows
private theorem box26369_3_gram4_run0_eq : (box26369_3_gram2_right.bind (run row26369Orientation.signs 1 0x9072)) = box26369_3_gram4_run0 := by decide +kernel

private theorem box26369_3_gram4_run : box26369_3_gram2_right.bind (run row26369Orientation.signs 1 0x9072) = box26369_3_gram4_run0 :=
  box26369_3_gram4_run0_eq

private def box26369_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_3_gram4_run0 0 0 4 7 (-151653121374307) false).map Grid.toRows)
private def box26369_3_gram4_left : Option (Grid 12) := box26369_3_gram4_leftRows.map Grid.ofRows
private theorem box26369_3_gram4_left_eq : splitChild? row26369Orientation.signs box26369_3_gram4_run0 0 0 4 7 (-151653121374307) false = box26369_3_gram4_left := by decide +kernel

private def box26369_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_3_gram4_run0 0 0 4 7 (-151653121374307) true).map Grid.toRows)
private def box26369_3_gram4_right : Option (Grid 12) := box26369_3_gram4_rightRows.map Grid.ofRows
private theorem box26369_3_gram4_right_eq : splitChild? row26369Orientation.signs box26369_3_gram4_run0 0 0 4 7 (-151653121374307) true = box26369_3_gram4_right := by decide +kernel

private def box26369_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_3_gram4_left.bind (run row26369Orientation.signs 2 0x75937340))).map Grid.toRows)
private def box26369_3_gram5_run0 : Option (Grid 12) := box26369_3_gram5_run0Rows.map Grid.ofRows
private theorem box26369_3_gram5_run0_eq : (box26369_3_gram4_left.bind (run row26369Orientation.signs 2 0x75937340)) = box26369_3_gram5_run0 := by decide +kernel

private theorem box26369_3_gram5_run : box26369_3_gram4_left.bind (run row26369Orientation.signs 2 0x75937340) = box26369_3_gram5_run0 :=
  box26369_3_gram5_run0_eq

def box26369_3_gram5 : Tree 12 := .close 2 0x75937340
private theorem box26369_3_gram5_checked : box26369_3_gram5.checkToFrom row26369Orientation.signs (fun _ => false) box26369_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box26369_3_gram5_run (by decide +kernel)

private def box26369_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_3_gram4_right.bind (run row26369Orientation.signs 2 0x70949074))).map Grid.toRows)
private def box26369_3_gram6_run0 : Option (Grid 12) := box26369_3_gram6_run0Rows.map Grid.ofRows
private theorem box26369_3_gram6_run0_eq : (box26369_3_gram4_right.bind (run row26369Orientation.signs 2 0x70949074)) = box26369_3_gram6_run0 := by decide +kernel

private theorem box26369_3_gram6_run : box26369_3_gram4_right.bind (run row26369Orientation.signs 2 0x70949074) = box26369_3_gram6_run0 :=
  box26369_3_gram6_run0_eq

def box26369_3_gram6 : Tree 12 := .close 2 0x70949074
private theorem box26369_3_gram6_checked : box26369_3_gram6.checkToFrom row26369Orientation.signs (fun _ => false) box26369_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box26369_3_gram6_run (by decide +kernel)

def box26369_3_gram4 : Tree 12 := .split 1 0x9072 4 7 (-151653121374307) box26369_3_gram5 box26369_3_gram6
private theorem box26369_3_gram4_checked : box26369_3_gram4.checkToFrom row26369Orientation.signs (fun _ => false) box26369_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box26369_3_gram4_run box26369_3_gram4_left_eq box26369_3_gram4_right_eq box26369_3_gram5_checked box26369_3_gram6_checked

def box26369_3_gram2 : Tree 12 := .split 2 0x71947340 0 7 (63937605559042) box26369_3_gram3 box26369_3_gram4
private theorem box26369_3_gram2_checked : box26369_3_gram2.checkToFrom row26369Orientation.signs (fun _ => false) box26369_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box26369_3_gram2_run box26369_3_gram2_left_eq box26369_3_gram2_right_eq box26369_3_gram3_checked box26369_3_gram4_checked

private theorem box26369_3_gram7_run : box26369_3_gram1_right.bind (run row26369Orientation.signs 0 0x0) = box26369_3_gram1_right :=
  run_from_zero row26369Orientation.signs 0 box26369_3_gram1_right

private def box26369_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_3_gram1_right 0 0 4 7 (-63937605559043) false).map Grid.toRows)
private def box26369_3_gram7_left : Option (Grid 12) := box26369_3_gram7_leftRows.map Grid.ofRows
private theorem box26369_3_gram7_left_eq : splitChild? row26369Orientation.signs box26369_3_gram1_right 0 0 4 7 (-63937605559043) false = box26369_3_gram7_left := by decide +kernel

private def box26369_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_3_gram1_right 0 0 4 7 (-63937605559043) true).map Grid.toRows)
private def box26369_3_gram7_right : Option (Grid 12) := box26369_3_gram7_rightRows.map Grid.ofRows
private theorem box26369_3_gram7_right_eq : splitChild? row26369Orientation.signs box26369_3_gram1_right 0 0 4 7 (-63937605559043) true = box26369_3_gram7_right := by decide +kernel

private def box26369_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_3_gram7_left.bind (run row26369Orientation.signs 10 0x8093807373417041714090727041713071947340))).map Grid.toRows)
private def box26369_3_gram8_run0 : Option (Grid 12) := box26369_3_gram8_run0Rows.map Grid.ofRows
private theorem box26369_3_gram8_run0_eq : (box26369_3_gram7_left.bind (run row26369Orientation.signs 10 0x8093807373417041714090727041713071947340)) = box26369_3_gram8_run0 := by decide +kernel

private theorem box26369_3_gram8_run : box26369_3_gram7_left.bind (run row26369Orientation.signs 10 0x8093807373417041714090727041713071947340) = box26369_3_gram8_run0 :=
  box26369_3_gram8_run0_eq

private def box26369_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_3_gram8_run0 0 0 0 7 (87071706441114) false).map Grid.toRows)
private def box26369_3_gram8_left : Option (Grid 12) := box26369_3_gram8_leftRows.map Grid.ofRows
private theorem box26369_3_gram8_left_eq : splitChild? row26369Orientation.signs box26369_3_gram8_run0 0 0 0 7 (87071706441114) false = box26369_3_gram8_left := by decide +kernel

private def box26369_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_3_gram8_run0 0 0 0 7 (87071706441114) true).map Grid.toRows)
private def box26369_3_gram8_right : Option (Grid 12) := box26369_3_gram8_rightRows.map Grid.ofRows
private theorem box26369_3_gram8_right_eq : splitChild? row26369Orientation.signs box26369_3_gram8_run0 0 0 0 7 (87071706441114) true = box26369_3_gram8_right := by decide +kernel

private def box26369_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_3_gram8_left.bind (run row26369Orientation.signs 5 0x91749154547171407410))).map Grid.toRows)
private def box26369_3_gram9_run0 : Option (Grid 12) := box26369_3_gram9_run0Rows.map Grid.ofRows
private theorem box26369_3_gram9_run0_eq : (box26369_3_gram8_left.bind (run row26369Orientation.signs 5 0x91749154547171407410)) = box26369_3_gram9_run0 := by decide +kernel

private theorem box26369_3_gram9_run : box26369_3_gram8_left.bind (run row26369Orientation.signs 5 0x91749154547171407410) = box26369_3_gram9_run0 :=
  box26369_3_gram9_run0_eq

def box26369_3_gram9 : Tree 12 := .close 5 0x91749154547171407410
private theorem box26369_3_gram9_checked : box26369_3_gram9.checkToFrom row26369Orientation.signs (fun _ => false) box26369_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box26369_3_gram9_run (by decide +kernel)

private def box26369_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_3_gram8_right.bind (run row26369Orientation.signs 7 0x7094907490729283827032707340))).map Grid.toRows)
private def box26369_3_gram10_run0 : Option (Grid 12) := box26369_3_gram10_run0Rows.map Grid.ofRows
private theorem box26369_3_gram10_run0_eq : (box26369_3_gram8_right.bind (run row26369Orientation.signs 7 0x7094907490729283827032707340)) = box26369_3_gram10_run0 := by decide +kernel

private theorem box26369_3_gram10_run : box26369_3_gram8_right.bind (run row26369Orientation.signs 7 0x7094907490729283827032707340) = box26369_3_gram10_run0 :=
  box26369_3_gram10_run0_eq

def box26369_3_gram10 : Tree 12 := .close 7 0x7094907490729283827032707340
private theorem box26369_3_gram10_checked : box26369_3_gram10.checkToFrom row26369Orientation.signs (fun _ => false) box26369_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box26369_3_gram10_run (by decide +kernel)

def box26369_3_gram8 : Tree 12 := .split 10 0x8093807373417041714090727041713071947340 0 7 (87071706441114) box26369_3_gram9 box26369_3_gram10
private theorem box26369_3_gram8_checked : box26369_3_gram8.checkToFrom row26369Orientation.signs (fun _ => false) box26369_3_gram7_left = true :=
  Tree.checkToFrom_split_eq box26369_3_gram8_run box26369_3_gram8_left_eq box26369_3_gram8_right_eq box26369_3_gram9_checked box26369_3_gram10_checked

private def box26369_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_3_gram7_right.bind (run row26369Orientation.signs 1 0x7194))).map Grid.toRows)
private def box26369_3_gram11_run0 : Option (Grid 12) := box26369_3_gram11_run0Rows.map Grid.ofRows
private theorem box26369_3_gram11_run0_eq : (box26369_3_gram7_right.bind (run row26369Orientation.signs 1 0x7194)) = box26369_3_gram11_run0 := by decide +kernel

private theorem box26369_3_gram11_run : box26369_3_gram7_right.bind (run row26369Orientation.signs 1 0x7194) = box26369_3_gram11_run0 :=
  box26369_3_gram11_run0_eq

private def box26369_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_3_gram11_run0 0 0 0 7 (63937605559042) false).map Grid.toRows)
private def box26369_3_gram11_left : Option (Grid 12) := box26369_3_gram11_leftRows.map Grid.ofRows
private theorem box26369_3_gram11_left_eq : splitChild? row26369Orientation.signs box26369_3_gram11_run0 0 0 0 7 (63937605559042) false = box26369_3_gram11_left := by decide +kernel

private def box26369_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_3_gram11_run0 0 0 0 7 (63937605559042) true).map Grid.toRows)
private def box26369_3_gram11_right : Option (Grid 12) := box26369_3_gram11_rightRows.map Grid.ofRows
private theorem box26369_3_gram11_right_eq : splitChild? row26369Orientation.signs box26369_3_gram11_run0 0 0 0 7 (63937605559042) true = box26369_3_gram11_right := by decide +kernel

private def box26369_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_3_gram11_left.bind (run row26369Orientation.signs 25 0x9853937292414231427021307320321085a792817541a82121303210759885a7a19591742174a8b282713270734071407120))).map Grid.toRows)
private def box26369_3_gram12_run0 : Option (Grid 12) := box26369_3_gram12_run0Rows.map Grid.ofRows
private theorem box26369_3_gram12_run0_eq : (box26369_3_gram11_left.bind (run row26369Orientation.signs 25 0x9853937292414231427021307320321085a792817541a82121303210759885a7a19591742174a8b282713270734071407120)) = box26369_3_gram12_run0 := by decide +kernel

private theorem box26369_3_gram12_run : box26369_3_gram11_left.bind (run row26369Orientation.signs 25 0x9853937292414231427021307320321085a792817541a82121303210759885a7a19591742174a8b282713270734071407120) = box26369_3_gram12_run0 :=
  box26369_3_gram12_run0_eq

def box26369_3_gram12 : Tree 12 := .close 25 0x9853937292414231427021307320321085a792817541a82121303210759885a7a19591742174a8b282713270734071407120
private theorem box26369_3_gram12_checked : box26369_3_gram12.checkToFrom row26369Orientation.signs (fun _ => false) box26369_3_gram11_left = true :=
  Tree.checkToFrom_close_eq box26369_3_gram12_run (by decide +kernel)

private def box26369_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_3_gram11_right.bind (run row26369Orientation.signs 31 0x91859851914085a7a8219130a195907292818270913021303210804390729281847082702130321080939072213032109274754142703270734071407130))).map Grid.toRows)
private def box26369_3_gram13_run0 : Option (Grid 12) := box26369_3_gram13_run0Rows.map Grid.ofRows
private theorem box26369_3_gram13_run0_eq : (box26369_3_gram11_right.bind (run row26369Orientation.signs 31 0x91859851914085a7a8219130a195907292818270913021303210804390729281847082702130321080939072213032109274754142703270734071407130)) = box26369_3_gram13_run0 := by decide +kernel

private theorem box26369_3_gram13_run : box26369_3_gram11_right.bind (run row26369Orientation.signs 31 0x91859851914085a7a8219130a195907292818270913021303210804390729281847082702130321080939072213032109274754142703270734071407130) = box26369_3_gram13_run0 :=
  box26369_3_gram13_run0_eq

def box26369_3_gram13 : Tree 12 := .close 31 0x91859851914085a7a8219130a195907292818270913021303210804390729281847082702130321080939072213032109274754142703270734071407130
private theorem box26369_3_gram13_checked : box26369_3_gram13.checkToFrom row26369Orientation.signs (fun _ => false) box26369_3_gram11_right = true :=
  Tree.checkToFrom_close_eq box26369_3_gram13_run (by decide +kernel)

def box26369_3_gram11 : Tree 12 := .split 1 0x7194 0 7 (63937605559042) box26369_3_gram12 box26369_3_gram13
private theorem box26369_3_gram11_checked : box26369_3_gram11.checkToFrom row26369Orientation.signs (fun _ => false) box26369_3_gram7_right = true :=
  Tree.checkToFrom_split_eq box26369_3_gram11_run box26369_3_gram11_left_eq box26369_3_gram11_right_eq box26369_3_gram12_checked box26369_3_gram13_checked

def box26369_3_gram7 : Tree 12 := .split 0 0x0 4 7 (-63937605559043) box26369_3_gram8 box26369_3_gram11
private theorem box26369_3_gram7_checked : box26369_3_gram7.checkToFrom row26369Orientation.signs (fun _ => false) box26369_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box26369_3_gram7_run box26369_3_gram7_left_eq box26369_3_gram7_right_eq box26369_3_gram8_checked box26369_3_gram11_checked

def box26369_3_gram1 : Tree 12 := .split 0 0x0 4 7 (-111046945961444) box26369_3_gram2 box26369_3_gram7
private theorem box26369_3_gram1_checked : box26369_3_gram1.checkToFrom row26369Orientation.signs (fun _ => false) box26369_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box26369_3_gram1_run box26369_3_gram1_left_eq box26369_3_gram1_right_eq box26369_3_gram2_checked box26369_3_gram7_checked

private theorem box26369_3_gram14_run : box26369_3_gram0_right.bind (run row26369Orientation.signs 0 0x0) = box26369_3_gram0_right :=
  run_from_zero row26369Orientation.signs 0 box26369_3_gram0_right

private def box26369_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_3_gram0_right 0 0 4 7 (-111046945961444) false).map Grid.toRows)
private def box26369_3_gram14_left : Option (Grid 12) := box26369_3_gram14_leftRows.map Grid.ofRows
private theorem box26369_3_gram14_left_eq : splitChild? row26369Orientation.signs box26369_3_gram0_right 0 0 4 7 (-111046945961444) false = box26369_3_gram14_left := by decide +kernel

private def box26369_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_3_gram0_right 0 0 4 7 (-111046945961444) true).map Grid.toRows)
private def box26369_3_gram14_right : Option (Grid 12) := box26369_3_gram14_rightRows.map Grid.ofRows
private theorem box26369_3_gram14_right_eq : splitChild? row26369Orientation.signs box26369_3_gram0_right 0 0 4 7 (-111046945961444) true = box26369_3_gram14_right := by decide +kernel

private theorem box26369_3_gram15_run : box26369_3_gram14_left.bind (run row26369Orientation.signs 0 0x0) = box26369_3_gram14_left :=
  run_from_zero row26369Orientation.signs 0 box26369_3_gram14_left

private def box26369_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_3_gram14_left 0 0 0 7 (158156286363844) false).map Grid.toRows)
private def box26369_3_gram15_left : Option (Grid 12) := box26369_3_gram15_leftRows.map Grid.ofRows
private theorem box26369_3_gram15_left_eq : splitChild? row26369Orientation.signs box26369_3_gram14_left 0 0 0 7 (158156286363844) false = box26369_3_gram15_left := by decide +kernel

private def box26369_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_3_gram14_left 0 0 0 7 (158156286363844) true).map Grid.toRows)
private def box26369_3_gram15_right : Option (Grid 12) := box26369_3_gram15_rightRows.map Grid.ofRows
private theorem box26369_3_gram15_right_eq : splitChild? row26369Orientation.signs box26369_3_gram14_left 0 0 0 7 (158156286363844) true = box26369_3_gram15_right := by decide +kernel

private def box26369_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_3_gram15_left.bind (run row26369Orientation.signs 1 0x7340))).map Grid.toRows)
private def box26369_3_gram16_run0 : Option (Grid 12) := box26369_3_gram16_run0Rows.map Grid.ofRows
private theorem box26369_3_gram16_run0_eq : (box26369_3_gram15_left.bind (run row26369Orientation.signs 1 0x7340)) = box26369_3_gram16_run0 := by decide +kernel

private theorem box26369_3_gram16_run : box26369_3_gram15_left.bind (run row26369Orientation.signs 1 0x7340) = box26369_3_gram16_run0 :=
  box26369_3_gram16_run0_eq

private def box26369_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_3_gram16_run0 0 0 4 7 (-158156286363845) false).map Grid.toRows)
private def box26369_3_gram16_left : Option (Grid 12) := box26369_3_gram16_leftRows.map Grid.ofRows
private theorem box26369_3_gram16_left_eq : splitChild? row26369Orientation.signs box26369_3_gram16_run0 0 0 4 7 (-158156286363845) false = box26369_3_gram16_left := by decide +kernel

private def box26369_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_3_gram16_run0 0 0 4 7 (-158156286363845) true).map Grid.toRows)
private def box26369_3_gram16_right : Option (Grid 12) := box26369_3_gram16_rightRows.map Grid.ofRows
private theorem box26369_3_gram16_right_eq : splitChild? row26369Orientation.signs box26369_3_gram16_run0 0 0 4 7 (-158156286363845) true = box26369_3_gram16_right := by decide +kernel

private def box26369_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_3_gram16_left.bind (run row26369Orientation.signs 6 0x719571949184759384737340))).map Grid.toRows)
private def box26369_3_gram17_run0 : Option (Grid 12) := box26369_3_gram17_run0Rows.map Grid.ofRows
private theorem box26369_3_gram17_run0_eq : (box26369_3_gram16_left.bind (run row26369Orientation.signs 6 0x719571949184759384737340)) = box26369_3_gram17_run0 := by decide +kernel

private theorem box26369_3_gram17_run : box26369_3_gram16_left.bind (run row26369Orientation.signs 6 0x719571949184759384737340) = box26369_3_gram17_run0 :=
  box26369_3_gram17_run0_eq

def box26369_3_gram17 : Tree 12 := .close 6 0x719571949184759384737340
private theorem box26369_3_gram17_checked : box26369_3_gram17.checkToFrom row26369Orientation.signs (fun _ => false) box26369_3_gram16_left = true :=
  Tree.checkToFrom_close_eq box26369_3_gram17_run (by decide +kernel)

private def box26369_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_3_gram16_right.bind (run row26369Orientation.signs 23 0xa18771a5a895a195a975759385a77395759454977594759885a75497a87675947621714071305497739575945497))).map Grid.toRows)
private def box26369_3_gram18_run0 : Option (Grid 12) := box26369_3_gram18_run0Rows.map Grid.ofRows
private theorem box26369_3_gram18_run0_eq : (box26369_3_gram16_right.bind (run row26369Orientation.signs 23 0xa18771a5a895a195a975759385a77395759454977594759885a75497a87675947621714071305497739575945497)) = box26369_3_gram18_run0 := by decide +kernel

private theorem box26369_3_gram18_run : box26369_3_gram16_right.bind (run row26369Orientation.signs 23 0xa18771a5a895a195a975759385a77395759454977594759885a75497a87675947621714071305497739575945497) = box26369_3_gram18_run0 :=
  box26369_3_gram18_run0_eq

def box26369_3_gram18 : Tree 12 := .close 23 0xa18771a5a895a195a975759385a77395759454977594759885a75497a87675947621714071305497739575945497
private theorem box26369_3_gram18_checked : box26369_3_gram18.checkToFrom row26369Orientation.signs (fun _ => false) box26369_3_gram16_right = true :=
  Tree.checkToFrom_close_eq box26369_3_gram18_run (by decide +kernel)

def box26369_3_gram16 : Tree 12 := .split 1 0x7340 4 7 (-158156286363845) box26369_3_gram17 box26369_3_gram18
private theorem box26369_3_gram16_checked : box26369_3_gram16.checkToFrom row26369Orientation.signs (fun _ => false) box26369_3_gram15_left = true :=
  Tree.checkToFrom_split_eq box26369_3_gram16_run box26369_3_gram16_left_eq box26369_3_gram16_right_eq box26369_3_gram17_checked box26369_3_gram18_checked

private def box26369_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_3_gram15_right.bind (run row26369Orientation.signs 7 0x6072769496409083827080747340))).map Grid.toRows)
private def box26369_3_gram19_run0 : Option (Grid 12) := box26369_3_gram19_run0Rows.map Grid.ofRows
private theorem box26369_3_gram19_run0_eq : (box26369_3_gram15_right.bind (run row26369Orientation.signs 7 0x6072769496409083827080747340)) = box26369_3_gram19_run0 := by decide +kernel

private theorem box26369_3_gram19_run : box26369_3_gram15_right.bind (run row26369Orientation.signs 7 0x6072769496409083827080747340) = box26369_3_gram19_run0 :=
  box26369_3_gram19_run0_eq

private def box26369_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_3_gram19_run0 0 0 4 7 (-158156286363845) false).map Grid.toRows)
private def box26369_3_gram19_left : Option (Grid 12) := box26369_3_gram19_leftRows.map Grid.ofRows
private theorem box26369_3_gram19_left_eq : splitChild? row26369Orientation.signs box26369_3_gram19_run0 0 0 4 7 (-158156286363845) false = box26369_3_gram19_left := by decide +kernel

private def box26369_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_3_gram19_run0 0 0 4 7 (-158156286363845) true).map Grid.toRows)
private def box26369_3_gram19_right : Option (Grid 12) := box26369_3_gram19_rightRows.map Grid.ofRows
private theorem box26369_3_gram19_right_eq : splitChild? row26369Orientation.signs box26369_3_gram19_run0 0 0 4 7 (-158156286363845) true = box26369_3_gram19_right := by decide +kernel

private def box26369_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_3_gram19_left.bind (run row26369Orientation.signs 6 0x719591847184759384737340))).map Grid.toRows)
private def box26369_3_gram20_run0 : Option (Grid 12) := box26369_3_gram20_run0Rows.map Grid.ofRows
private theorem box26369_3_gram20_run0_eq : (box26369_3_gram19_left.bind (run row26369Orientation.signs 6 0x719591847184759384737340)) = box26369_3_gram20_run0 := by decide +kernel

private theorem box26369_3_gram20_run : box26369_3_gram19_left.bind (run row26369Orientation.signs 6 0x719591847184759384737340) = box26369_3_gram20_run0 :=
  box26369_3_gram20_run0_eq

def box26369_3_gram20 : Tree 12 := .close 6 0x719591847184759384737340
private theorem box26369_3_gram20_checked : box26369_3_gram20.checkToFrom row26369Orientation.signs (fun _ => false) box26369_3_gram19_left = true :=
  Tree.checkToFrom_close_eq box26369_3_gram20_run (by decide +kernel)

private def box26369_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_3_gram19_right.bind (run row26369Orientation.signs 32 0x539885a7549775947194a8212130759885a75497a195a97575949154a82132702130759885a754977395a195a97575949154a82132702130759885a754977395a195a97575949154a82132702130759885a754977395a195a97575949154a82132702130759885a75497a8767395a195a97576947594915432709640759885a75497739575946072759885a75497a876769475949640759885a7549775946072759885a75497a876769475949640759885a7549775946072759885a75497a87676949640))).map Grid.toRows)
private def box26369_3_gram21_run0 : Option (Grid 12) := box26369_3_gram21_run0Rows.map Grid.ofRows
private theorem box26369_3_gram21_run0_eq : (box26369_3_gram19_right.bind (run row26369Orientation.signs 32 0x539885a7549775947194a8212130759885a75497a195a97575949154a82132702130759885a754977395a195a97575949154a82132702130759885a754977395a195a97575949154a82132702130759885a754977395a195a97575949154a82132702130759885a75497a8767395a195a97576947594915432709640759885a75497739575946072759885a75497a876769475949640759885a7549775946072759885a75497a876769475949640759885a7549775946072759885a75497a87676949640)) = box26369_3_gram21_run0 := by decide +kernel

private def box26369_3_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_3_gram21_run0.bind (run row26369Orientation.signs 32 0x539885a7549775947194a8212130759885a75497a195a97575949154a82132702130759885a754977395a195a97575949154a82132702130759885a754977395a195a97575949154a82132702130759885a754977395a195a97575949154a82132702130759885a75497a8767395a195a97576947594915432709640759885a754977395))).map Grid.toRows)
private def box26369_3_gram21_run32 : Option (Grid 12) := box26369_3_gram21_run32Rows.map Grid.ofRows
private theorem box26369_3_gram21_run32_eq : (box26369_3_gram21_run0.bind (run row26369Orientation.signs 32 0x539885a7549775947194a8212130759885a75497a195a97575949154a82132702130759885a754977395a195a97575949154a82132702130759885a754977395a195a97575949154a82132702130759885a754977395a195a97575949154a82132702130759885a75497a8767395a195a97576947594915432709640759885a754977395)) = box26369_3_gram21_run32 := by decide +kernel

private def box26369_3_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_3_gram21_run32.bind (run row26369Orientation.signs 32 0x539885a7549775947194a8212130759885a75497a195a97575949154a82132702130759885a754977395a195a97575949154a82132702130759885a754977395a195a975))).map Grid.toRows)
private def box26369_3_gram21_run64 : Option (Grid 12) := box26369_3_gram21_run64Rows.map Grid.ofRows
private theorem box26369_3_gram21_run64_eq : (box26369_3_gram21_run32.bind (run row26369Orientation.signs 32 0x539885a7549775947194a8212130759885a75497a195a97575949154a82132702130759885a754977395a195a97575949154a82132702130759885a754977395a195a975)) = box26369_3_gram21_run64 := by decide +kernel

private def box26369_3_gram21_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_3_gram21_run64.bind (run row26369Orientation.signs 2 0x539885a7))).map Grid.toRows)
private def box26369_3_gram21_run96 : Option (Grid 12) := box26369_3_gram21_run96Rows.map Grid.ofRows
private theorem box26369_3_gram21_run96_eq : (box26369_3_gram21_run64.bind (run row26369Orientation.signs 2 0x539885a7)) = box26369_3_gram21_run96 := by decide +kernel

private theorem box26369_3_gram21_run : box26369_3_gram19_right.bind (run row26369Orientation.signs 98 0x539885a7549775947194a8212130759885a75497a195a97575949154a82132702130759885a754977395a195a97575949154a82132702130759885a754977395a195a97575949154a82132702130759885a754977395a195a97575949154a82132702130759885a75497a8767395a195a97576947594915432709640759885a75497739575946072759885a75497a876769475949640759885a7549775946072759885a75497a876769475949640759885a7549775946072759885a75497a87676949640) = box26369_3_gram21_run96 :=
  run_from_eq row26369Orientation.signs 32 66 0x539885a7549775947194a8212130759885a75497a195a97575949154a82132702130759885a754977395a195a97575949154a82132702130759885a754977395a195a97575949154a82132702130759885a754977395a195a97575949154a82132702130759885a75497a8767395a195a97576947594915432709640759885a75497739575946072759885a75497a876769475949640759885a7549775946072759885a75497a876769475949640759885a7549775946072759885a75497a87676949640 box26369_3_gram21_run0_eq (run_from_eq row26369Orientation.signs 32 34 0x539885a7549775947194a8212130759885a75497a195a97575949154a82132702130759885a754977395a195a97575949154a82132702130759885a754977395a195a97575949154a82132702130759885a754977395a195a97575949154a82132702130759885a75497a8767395a195a97576947594915432709640759885a754977395 box26369_3_gram21_run32_eq (run_from_eq row26369Orientation.signs 32 2 0x539885a7549775947194a8212130759885a75497a195a97575949154a82132702130759885a754977395a195a97575949154a82132702130759885a754977395a195a975 box26369_3_gram21_run64_eq (box26369_3_gram21_run96_eq)))

private def box26369_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_3_gram21_run96 0 0 0 7 (181710956565044) false).map Grid.toRows)
private def box26369_3_gram21_left : Option (Grid 12) := box26369_3_gram21_leftRows.map Grid.ofRows
private theorem box26369_3_gram21_left_eq : splitChild? row26369Orientation.signs box26369_3_gram21_run96 0 0 0 7 (181710956565044) false = box26369_3_gram21_left := by decide +kernel

private def box26369_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_3_gram21_run96 0 0 0 7 (181710956565044) true).map Grid.toRows)
private def box26369_3_gram21_right : Option (Grid 12) := box26369_3_gram21_rightRows.map Grid.ofRows
private theorem box26369_3_gram21_right_eq : splitChild? row26369Orientation.signs box26369_3_gram21_run96 0 0 0 7 (181710956565044) true = box26369_3_gram21_right := by decide +kernel

private def box26369_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_3_gram21_left.bind (run row26369Orientation.signs 6 0x519491849853845384717130))).map Grid.toRows)
private def box26369_3_gram22_run0 : Option (Grid 12) := box26369_3_gram22_run0Rows.map Grid.ofRows
private theorem box26369_3_gram22_run0_eq : (box26369_3_gram21_left.bind (run row26369Orientation.signs 6 0x519491849853845384717130)) = box26369_3_gram22_run0 := by decide +kernel

private theorem box26369_3_gram22_run : box26369_3_gram21_left.bind (run row26369Orientation.signs 6 0x519491849853845384717130) = box26369_3_gram22_run0 :=
  box26369_3_gram22_run0_eq

def box26369_3_gram22 : Tree 12 := .close 6 0x519491849853845384717130
private theorem box26369_3_gram22_checked : box26369_3_gram22.checkToFrom row26369Orientation.signs (fun _ => false) box26369_3_gram21_left = true :=
  Tree.checkToFrom_close_eq box26369_3_gram22_run (by decide +kernel)

private def box26369_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_3_gram21_right.bind (run row26369Orientation.signs 7 0x9184915498538453548184717130))).map Grid.toRows)
private def box26369_3_gram23_run0 : Option (Grid 12) := box26369_3_gram23_run0Rows.map Grid.ofRows
private theorem box26369_3_gram23_run0_eq : (box26369_3_gram21_right.bind (run row26369Orientation.signs 7 0x9184915498538453548184717130)) = box26369_3_gram23_run0 := by decide +kernel

private theorem box26369_3_gram23_run : box26369_3_gram21_right.bind (run row26369Orientation.signs 7 0x9184915498538453548184717130) = box26369_3_gram23_run0 :=
  box26369_3_gram23_run0_eq

def box26369_3_gram23 : Tree 12 := .close 7 0x9184915498538453548184717130
private theorem box26369_3_gram23_checked : box26369_3_gram23.checkToFrom row26369Orientation.signs (fun _ => false) box26369_3_gram21_right = true :=
  Tree.checkToFrom_close_eq box26369_3_gram23_run (by decide +kernel)

def box26369_3_gram21 : Tree 12 := .split 98 0x539885a7549775947194a8212130759885a75497a195a97575949154a82132702130759885a754977395a195a97575949154a82132702130759885a754977395a195a97575949154a82132702130759885a754977395a195a97575949154a82132702130759885a75497a8767395a195a97576947594915432709640759885a75497739575946072759885a75497a876769475949640759885a7549775946072759885a75497a876769475949640759885a7549775946072759885a75497a87676949640 0 7 (181710956565044) box26369_3_gram22 box26369_3_gram23
private theorem box26369_3_gram21_checked : box26369_3_gram21.checkToFrom row26369Orientation.signs (fun _ => false) box26369_3_gram19_right = true :=
  Tree.checkToFrom_split_eq box26369_3_gram21_run box26369_3_gram21_left_eq box26369_3_gram21_right_eq box26369_3_gram22_checked box26369_3_gram23_checked

def box26369_3_gram19 : Tree 12 := .split 7 0x6072769496409083827080747340 4 7 (-158156286363845) box26369_3_gram20 box26369_3_gram21
private theorem box26369_3_gram19_checked : box26369_3_gram19.checkToFrom row26369Orientation.signs (fun _ => false) box26369_3_gram15_right = true :=
  Tree.checkToFrom_split_eq box26369_3_gram19_run box26369_3_gram19_left_eq box26369_3_gram19_right_eq box26369_3_gram20_checked box26369_3_gram21_checked

def box26369_3_gram15 : Tree 12 := .split 0 0x0 0 7 (158156286363844) box26369_3_gram16 box26369_3_gram19
private theorem box26369_3_gram15_checked : box26369_3_gram15.checkToFrom row26369Orientation.signs (fun _ => false) box26369_3_gram14_left = true :=
  Tree.checkToFrom_split_eq box26369_3_gram15_run box26369_3_gram15_left_eq box26369_3_gram15_right_eq box26369_3_gram16_checked box26369_3_gram19_checked

private theorem box26369_3_gram24_run : box26369_3_gram14_right.bind (run row26369Orientation.signs 0 0x0) = box26369_3_gram14_right :=
  run_from_zero row26369Orientation.signs 0 box26369_3_gram14_right

private def box26369_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_3_gram14_right 0 0 0 7 (158156286363844) false).map Grid.toRows)
private def box26369_3_gram24_left : Option (Grid 12) := box26369_3_gram24_leftRows.map Grid.ofRows
private theorem box26369_3_gram24_left_eq : splitChild? row26369Orientation.signs box26369_3_gram14_right 0 0 0 7 (158156286363844) false = box26369_3_gram24_left := by decide +kernel

private def box26369_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_3_gram14_right 0 0 0 7 (158156286363844) true).map Grid.toRows)
private def box26369_3_gram24_right : Option (Grid 12) := box26369_3_gram24_rightRows.map Grid.ofRows
private theorem box26369_3_gram24_right_eq : splitChild? row26369Orientation.signs box26369_3_gram14_right 0 0 0 7 (158156286363844) true = box26369_3_gram24_right := by decide +kernel

private def box26369_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_3_gram24_left.bind (run row26369Orientation.signs 1 0x7130))).map Grid.toRows)
private def box26369_3_gram25_run0 : Option (Grid 12) := box26369_3_gram25_run0Rows.map Grid.ofRows
private theorem box26369_3_gram25_run0_eq : (box26369_3_gram24_left.bind (run row26369Orientation.signs 1 0x7130)) = box26369_3_gram25_run0 := by decide +kernel

private theorem box26369_3_gram25_run : box26369_3_gram24_left.bind (run row26369Orientation.signs 1 0x7130) = box26369_3_gram25_run0 :=
  box26369_3_gram25_run0_eq

private def box26369_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_3_gram25_run0 0 0 4 7 (-63937605559043) false).map Grid.toRows)
private def box26369_3_gram25_left : Option (Grid 12) := box26369_3_gram25_leftRows.map Grid.ofRows
private theorem box26369_3_gram25_left_eq : splitChild? row26369Orientation.signs box26369_3_gram25_run0 0 0 4 7 (-63937605559043) false = box26369_3_gram25_left := by decide +kernel

private def box26369_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_3_gram25_run0 0 0 4 7 (-63937605559043) true).map Grid.toRows)
private def box26369_3_gram25_right : Option (Grid 12) := box26369_3_gram25_rightRows.map Grid.ofRows
private theorem box26369_3_gram25_right_eq : splitChild? row26369Orientation.signs box26369_3_gram25_run0 0 0 4 7 (-63937605559043) true = box26369_3_gram25_right := by decide +kernel

private theorem box26369_3_gram26_run : box26369_3_gram25_left.bind (run row26369Orientation.signs 0 0x0) = box26369_3_gram25_left :=
  run_from_zero row26369Orientation.signs 0 box26369_3_gram25_left

private def box26369_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_3_gram25_left 0 0 0 7 (134601616162643) false).map Grid.toRows)
private def box26369_3_gram26_left : Option (Grid 12) := box26369_3_gram26_leftRows.map Grid.ofRows
private theorem box26369_3_gram26_left_eq : splitChild? row26369Orientation.signs box26369_3_gram25_left 0 0 0 7 (134601616162643) false = box26369_3_gram26_left := by decide +kernel

private def box26369_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_3_gram25_left 0 0 0 7 (134601616162643) true).map Grid.toRows)
private def box26369_3_gram26_right : Option (Grid 12) := box26369_3_gram26_rightRows.map Grid.ofRows
private theorem box26369_3_gram26_right_eq : splitChild? row26369Orientation.signs box26369_3_gram25_left 0 0 0 7 (134601616162643) true = box26369_3_gram26_right := by decide +kernel

private def box26369_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_3_gram26_left.bind (run row26369Orientation.signs 7 0x4097907490729283827332707340))).map Grid.toRows)
private def box26369_3_gram27_run0 : Option (Grid 12) := box26369_3_gram27_run0Rows.map Grid.ofRows
private theorem box26369_3_gram27_run0_eq : (box26369_3_gram26_left.bind (run row26369Orientation.signs 7 0x4097907490729283827332707340)) = box26369_3_gram27_run0 := by decide +kernel

private theorem box26369_3_gram27_run : box26369_3_gram26_left.bind (run row26369Orientation.signs 7 0x4097907490729283827332707340) = box26369_3_gram27_run0 :=
  box26369_3_gram27_run0_eq

def box26369_3_gram27 : Tree 12 := .close 7 0x4097907490729283827332707340
private theorem box26369_3_gram27_checked : box26369_3_gram27.checkToFrom row26369Orientation.signs (fun _ => false) box26369_3_gram26_left = true :=
  Tree.checkToFrom_close_eq box26369_3_gram27_run (by decide +kernel)

private def box26369_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_3_gram26_right.bind (run row26369Orientation.signs 14 0xa195a982a18221808270913080979074809390729283827332707340))).map Grid.toRows)
private def box26369_3_gram28_run0 : Option (Grid 12) := box26369_3_gram28_run0Rows.map Grid.ofRows
private theorem box26369_3_gram28_run0_eq : (box26369_3_gram26_right.bind (run row26369Orientation.signs 14 0xa195a982a18221808270913080979074809390729283827332707340)) = box26369_3_gram28_run0 := by decide +kernel

private theorem box26369_3_gram28_run : box26369_3_gram26_right.bind (run row26369Orientation.signs 14 0xa195a982a18221808270913080979074809390729283827332707340) = box26369_3_gram28_run0 :=
  box26369_3_gram28_run0_eq

def box26369_3_gram28 : Tree 12 := .close 14 0xa195a982a18221808270913080979074809390729283827332707340
private theorem box26369_3_gram28_checked : box26369_3_gram28.checkToFrom row26369Orientation.signs (fun _ => false) box26369_3_gram26_right = true :=
  Tree.checkToFrom_close_eq box26369_3_gram28_run (by decide +kernel)

def box26369_3_gram26 : Tree 12 := .split 0 0x0 0 7 (134601616162643) box26369_3_gram27 box26369_3_gram28
private theorem box26369_3_gram26_checked : box26369_3_gram26.checkToFrom row26369Orientation.signs (fun _ => false) box26369_3_gram25_left = true :=
  Tree.checkToFrom_split_eq box26369_3_gram26_run box26369_3_gram26_left_eq box26369_3_gram26_right_eq box26369_3_gram27_checked box26369_3_gram28_checked

private def box26369_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_3_gram25_right.bind (run row26369Orientation.signs 32 0xa098a0978074a95380439072a871a9518431a8219280a38771a5a195819580939072a951a0519041a82184909280218082709140759885a7a187a19580939072a8219280218082709130759885a7a19580939072a8219280218082709130a19580939072928082709130809390729280827080939072928082708093907292744271427073407140))).map Grid.toRows)
private def box26369_3_gram29_run0 : Option (Grid 12) := box26369_3_gram29_run0Rows.map Grid.ofRows
private theorem box26369_3_gram29_run0_eq : (box26369_3_gram25_right.bind (run row26369Orientation.signs 32 0xa098a0978074a95380439072a871a9518431a8219280a38771a5a195819580939072a951a0519041a82184909280218082709140759885a7a187a19580939072a8219280218082709130759885a7a19580939072a8219280218082709130a19580939072928082709130809390729280827080939072928082708093907292744271427073407140)) = box26369_3_gram29_run0 := by decide +kernel

private def box26369_3_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_3_gram29_run0.bind (run row26369Orientation.signs 32 0xa098a0978074a95380439072a871a9518431a8219280a38771a5a195819580939072a951a0519041a82184909280218082709140759885a7a187a19580939072a821928021808270))).map Grid.toRows)
private def box26369_3_gram29_run32 : Option (Grid 12) := box26369_3_gram29_run32Rows.map Grid.ofRows
private theorem box26369_3_gram29_run32_eq : (box26369_3_gram29_run0.bind (run row26369Orientation.signs 32 0xa098a0978074a95380439072a871a9518431a8219280a38771a5a195819580939072a951a0519041a82184909280218082709140759885a7a187a19580939072a821928021808270)) = box26369_3_gram29_run32 := by decide +kernel

private def box26369_3_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_3_gram29_run32.bind (run row26369Orientation.signs 4 0xa098a0978074a953))).map Grid.toRows)
private def box26369_3_gram29_run64 : Option (Grid 12) := box26369_3_gram29_run64Rows.map Grid.ofRows
private theorem box26369_3_gram29_run64_eq : (box26369_3_gram29_run32.bind (run row26369Orientation.signs 4 0xa098a0978074a953)) = box26369_3_gram29_run64 := by decide +kernel

private theorem box26369_3_gram29_run : box26369_3_gram25_right.bind (run row26369Orientation.signs 68 0xa098a0978074a95380439072a871a9518431a8219280a38771a5a195819580939072a951a0519041a82184909280218082709140759885a7a187a19580939072a8219280218082709130759885a7a19580939072a8219280218082709130a19580939072928082709130809390729280827080939072928082708093907292744271427073407140) = box26369_3_gram29_run64 :=
  run_from_eq row26369Orientation.signs 32 36 0xa098a0978074a95380439072a871a9518431a8219280a38771a5a195819580939072a951a0519041a82184909280218082709140759885a7a187a19580939072a8219280218082709130759885a7a19580939072a8219280218082709130a19580939072928082709130809390729280827080939072928082708093907292744271427073407140 box26369_3_gram29_run0_eq (run_from_eq row26369Orientation.signs 32 4 0xa098a0978074a95380439072a871a9518431a8219280a38771a5a195819580939072a951a0519041a82184909280218082709140759885a7a187a19580939072a821928021808270 box26369_3_gram29_run32_eq (box26369_3_gram29_run64_eq))

def box26369_3_gram29 : Tree 12 := .close 68 0xa098a0978074a95380439072a871a9518431a8219280a38771a5a195819580939072a951a0519041a82184909280218082709140759885a7a187a19580939072a8219280218082709130759885a7a19580939072a8219280218082709130a19580939072928082709130809390729280827080939072928082708093907292744271427073407140
private theorem box26369_3_gram29_checked : box26369_3_gram29.checkToFrom row26369Orientation.signs (fun _ => false) box26369_3_gram25_right = true :=
  Tree.checkToFrom_close_eq box26369_3_gram29_run (by decide +kernel)

def box26369_3_gram25 : Tree 12 := .split 1 0x7130 4 7 (-63937605559043) box26369_3_gram26 box26369_3_gram29
private theorem box26369_3_gram25_checked : box26369_3_gram25.checkToFrom row26369Orientation.signs (fun _ => false) box26369_3_gram24_left = true :=
  Tree.checkToFrom_split_eq box26369_3_gram25_run box26369_3_gram25_left_eq box26369_3_gram25_right_eq box26369_3_gram26_checked box26369_3_gram29_checked

private def box26369_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_3_gram24_right.bind (run row26369Orientation.signs 1 0x8072))).map Grid.toRows)
private def box26369_3_gram30_run0 : Option (Grid 12) := box26369_3_gram30_run0Rows.map Grid.ofRows
private theorem box26369_3_gram30_run0_eq : (box26369_3_gram24_right.bind (run row26369Orientation.signs 1 0x8072)) = box26369_3_gram30_run0 := by decide +kernel

private theorem box26369_3_gram30_run : box26369_3_gram24_right.bind (run row26369Orientation.signs 1 0x8072) = box26369_3_gram30_run0 :=
  box26369_3_gram30_run0_eq

private def box26369_3_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_3_gram30_run0 0 0 4 7 (-63937605559043) false).map Grid.toRows)
private def box26369_3_gram30_left : Option (Grid 12) := box26369_3_gram30_leftRows.map Grid.ofRows
private theorem box26369_3_gram30_left_eq : splitChild? row26369Orientation.signs box26369_3_gram30_run0 0 0 4 7 (-63937605559043) false = box26369_3_gram30_left := by decide +kernel

private def box26369_3_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_3_gram30_run0 0 0 4 7 (-63937605559043) true).map Grid.toRows)
private def box26369_3_gram30_right : Option (Grid 12) := box26369_3_gram30_rightRows.map Grid.ofRows
private theorem box26369_3_gram30_right_eq : splitChild? row26369Orientation.signs box26369_3_gram30_run0 0 0 4 7 (-63937605559043) true = box26369_3_gram30_right := by decide +kernel

private theorem box26369_3_gram31_run : box26369_3_gram30_left.bind (run row26369Orientation.signs 0 0x0) = box26369_3_gram30_left :=
  run_from_zero row26369Orientation.signs 0 box26369_3_gram30_left

private def box26369_3_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_3_gram30_left 0 0 0 7 (181710956565044) false).map Grid.toRows)
private def box26369_3_gram31_left : Option (Grid 12) := box26369_3_gram31_leftRows.map Grid.ofRows
private theorem box26369_3_gram31_left_eq : splitChild? row26369Orientation.signs box26369_3_gram30_left 0 0 0 7 (181710956565044) false = box26369_3_gram31_left := by decide +kernel

private def box26369_3_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_3_gram30_left 0 0 0 7 (181710956565044) true).map Grid.toRows)
private def box26369_3_gram31_right : Option (Grid 12) := box26369_3_gram31_rightRows.map Grid.ofRows
private theorem box26369_3_gram31_right_eq : splitChild? row26369Orientation.signs box26369_3_gram30_left 0 0 0 7 (181710956565044) true = box26369_3_gram31_right := by decide +kernel

private def box26369_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_3_gram31_left.bind (run row26369Orientation.signs 20 0x93a5a374a982a382a821928021808270a497a195809390728072a932a3879283a372827032707340))).map Grid.toRows)
private def box26369_3_gram32_run0 : Option (Grid 12) := box26369_3_gram32_run0Rows.map Grid.ofRows
private theorem box26369_3_gram32_run0_eq : (box26369_3_gram31_left.bind (run row26369Orientation.signs 20 0x93a5a374a982a382a821928021808270a497a195809390728072a932a3879283a372827032707340)) = box26369_3_gram32_run0 := by decide +kernel

private theorem box26369_3_gram32_run : box26369_3_gram31_left.bind (run row26369Orientation.signs 20 0x93a5a374a982a382a821928021808270a497a195809390728072a932a3879283a372827032707340) = box26369_3_gram32_run0 :=
  box26369_3_gram32_run0_eq

def box26369_3_gram32 : Tree 12 := .close 20 0x93a5a374a982a382a821928021808270a497a195809390728072a932a3879283a372827032707340
private theorem box26369_3_gram32_checked : box26369_3_gram32.checkToFrom row26369Orientation.signs (fun _ => false) box26369_3_gram31_left = true :=
  Tree.checkToFrom_close_eq box26369_3_gram32_run (by decide +kernel)

private def box26369_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_3_gram31_right.bind (run row26369Orientation.signs 28 0xa953a982a382a8218270a395a195a3748093a9829072807282712140a49742979283a93282718270714071302130a387a372327073407320))).map Grid.toRows)
private def box26369_3_gram33_run0 : Option (Grid 12) := box26369_3_gram33_run0Rows.map Grid.ofRows
private theorem box26369_3_gram33_run0_eq : (box26369_3_gram31_right.bind (run row26369Orientation.signs 28 0xa953a982a382a8218270a395a195a3748093a9829072807282712140a49742979283a93282718270714071302130a387a372327073407320)) = box26369_3_gram33_run0 := by decide +kernel

private theorem box26369_3_gram33_run : box26369_3_gram31_right.bind (run row26369Orientation.signs 28 0xa953a982a382a8218270a395a195a3748093a9829072807282712140a49742979283a93282718270714071302130a387a372327073407320) = box26369_3_gram33_run0 :=
  box26369_3_gram33_run0_eq

def box26369_3_gram33 : Tree 12 := .close 28 0xa953a982a382a8218270a395a195a3748093a9829072807282712140a49742979283a93282718270714071302130a387a372327073407320
private theorem box26369_3_gram33_checked : box26369_3_gram33.checkToFrom row26369Orientation.signs (fun _ => false) box26369_3_gram31_right = true :=
  Tree.checkToFrom_close_eq box26369_3_gram33_run (by decide +kernel)

def box26369_3_gram31 : Tree 12 := .split 0 0x0 0 7 (181710956565044) box26369_3_gram32 box26369_3_gram33
private theorem box26369_3_gram31_checked : box26369_3_gram31.checkToFrom row26369Orientation.signs (fun _ => false) box26369_3_gram30_left = true :=
  Tree.checkToFrom_split_eq box26369_3_gram31_run box26369_3_gram31_left_eq box26369_3_gram31_right_eq box26369_3_gram32_checked box26369_3_gram33_checked

private theorem box26369_3_gram34_run : box26369_3_gram30_right.bind (run row26369Orientation.signs 0 0x0) = box26369_3_gram30_right :=
  run_from_zero row26369Orientation.signs 0 box26369_3_gram30_right

private def box26369_3_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_3_gram30_right 0 0 0 7 (181710956565044) false).map Grid.toRows)
private def box26369_3_gram34_left : Option (Grid 12) := box26369_3_gram34_leftRows.map Grid.ofRows
private theorem box26369_3_gram34_left_eq : splitChild? row26369Orientation.signs box26369_3_gram30_right 0 0 0 7 (181710956565044) false = box26369_3_gram34_left := by decide +kernel

private def box26369_3_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_3_gram30_right 0 0 0 7 (181710956565044) true).map Grid.toRows)
private def box26369_3_gram34_right : Option (Grid 12) := box26369_3_gram34_rightRows.map Grid.ofRows
private theorem box26369_3_gram34_right_eq : splitChild? row26369Orientation.signs box26369_3_gram30_right 0 0 0 7 (181710956565044) true = box26369_3_gram34_right := by decide +kernel

private def box26369_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_3_gram34_left.bind (run row26369Orientation.signs 22 0xa395a982a382a872827121808270a3878093a872a37290728271327073402140927473418270427071407130))).map Grid.toRows)
private def box26369_3_gram35_run0 : Option (Grid 12) := box26369_3_gram35_run0Rows.map Grid.ofRows
private theorem box26369_3_gram35_run0_eq : (box26369_3_gram34_left.bind (run row26369Orientation.signs 22 0xa395a982a382a872827121808270a3878093a872a37290728271327073402140927473418270427071407130)) = box26369_3_gram35_run0 := by decide +kernel

private theorem box26369_3_gram35_run : box26369_3_gram34_left.bind (run row26369Orientation.signs 22 0xa395a982a382a872827121808270a3878093a872a37290728271327073402140927473418270427071407130) = box26369_3_gram35_run0 :=
  box26369_3_gram35_run0_eq

def box26369_3_gram35 : Tree 12 := .close 22 0xa395a982a382a872827121808270a3878093a872a37290728271327073402140927473418270427071407130
private theorem box26369_3_gram35_checked : box26369_3_gram35.checkToFrom row26369Orientation.signs (fun _ => false) box26369_3_gram34_left = true :=
  Tree.checkToFrom_close_eq box26369_3_gram35_run (by decide +kernel)

private def box26369_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_3_gram34_right.bind (run row26369Orientation.signs 26 0xa983a953a382a83282712180a387a39580938073a982a37290728271327073402130928382717341827032707340714071307320))).map Grid.toRows)
private def box26369_3_gram36_run0 : Option (Grid 12) := box26369_3_gram36_run0Rows.map Grid.ofRows
private theorem box26369_3_gram36_run0_eq : (box26369_3_gram34_right.bind (run row26369Orientation.signs 26 0xa983a953a382a83282712180a387a39580938073a982a37290728271327073402130928382717341827032707340714071307320)) = box26369_3_gram36_run0 := by decide +kernel

private theorem box26369_3_gram36_run : box26369_3_gram34_right.bind (run row26369Orientation.signs 26 0xa983a953a382a83282712180a387a39580938073a982a37290728271327073402130928382717341827032707340714071307320) = box26369_3_gram36_run0 :=
  box26369_3_gram36_run0_eq

def box26369_3_gram36 : Tree 12 := .close 26 0xa983a953a382a83282712180a387a39580938073a982a37290728271327073402130928382717341827032707340714071307320
private theorem box26369_3_gram36_checked : box26369_3_gram36.checkToFrom row26369Orientation.signs (fun _ => false) box26369_3_gram34_right = true :=
  Tree.checkToFrom_close_eq box26369_3_gram36_run (by decide +kernel)

def box26369_3_gram34 : Tree 12 := .split 0 0x0 0 7 (181710956565044) box26369_3_gram35 box26369_3_gram36
private theorem box26369_3_gram34_checked : box26369_3_gram34.checkToFrom row26369Orientation.signs (fun _ => false) box26369_3_gram30_right = true :=
  Tree.checkToFrom_split_eq box26369_3_gram34_run box26369_3_gram34_left_eq box26369_3_gram34_right_eq box26369_3_gram35_checked box26369_3_gram36_checked

def box26369_3_gram30 : Tree 12 := .split 1 0x8072 4 7 (-63937605559043) box26369_3_gram31 box26369_3_gram34
private theorem box26369_3_gram30_checked : box26369_3_gram30.checkToFrom row26369Orientation.signs (fun _ => false) box26369_3_gram24_right = true :=
  Tree.checkToFrom_split_eq box26369_3_gram30_run box26369_3_gram30_left_eq box26369_3_gram30_right_eq box26369_3_gram31_checked box26369_3_gram34_checked

def box26369_3_gram24 : Tree 12 := .split 0 0x0 0 7 (158156286363844) box26369_3_gram25 box26369_3_gram30
private theorem box26369_3_gram24_checked : box26369_3_gram24.checkToFrom row26369Orientation.signs (fun _ => false) box26369_3_gram14_right = true :=
  Tree.checkToFrom_split_eq box26369_3_gram24_run box26369_3_gram24_left_eq box26369_3_gram24_right_eq box26369_3_gram25_checked box26369_3_gram30_checked

def box26369_3_gram14 : Tree 12 := .split 0 0x0 4 7 (-111046945961444) box26369_3_gram15 box26369_3_gram24
private theorem box26369_3_gram14_checked : box26369_3_gram14.checkToFrom row26369Orientation.signs (fun _ => false) box26369_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box26369_3_gram14_run box26369_3_gram14_left_eq box26369_3_gram14_right_eq box26369_3_gram15_checked box26369_3_gram24_checked

def box26369_3_gram0 : Tree 12 := .split 11 0x7395759885a775988593549391539043a8b285312160 0 7 (111046945961443) box26369_3_gram1 box26369_3_gram14
private theorem box26369_3_gram0_checked : box26369_3_gram0.checkToFrom row26369Orientation.signs (fun _ => false) box26369_3_start = true :=
  Tree.checkToFrom_split_eq box26369_3_gram0_run box26369_3_gram0_left_eq box26369_3_gram0_right_eq box26369_3_gram1_checked box26369_3_gram14_checked

def box26369_3 : CoherenceTree 12 := .box box26369_3_gram0

theorem box26369_3_checked : box26369_3.withAngles row26369Pattern row26369Orientation.signs row26369Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26369Pattern) (s := row26369Orientation.signs) (cuts := row26369Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box26369_3_gram0)
    box26369_3_start_eq box26369_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
