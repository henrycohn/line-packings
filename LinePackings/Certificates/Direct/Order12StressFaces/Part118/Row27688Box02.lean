module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27688 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27688_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27688Pattern row27688Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box27688_2_start : Option (Grid 12) := box27688_2_startRows.map Grid.ofRows
private theorem box27688_2_start_eq : (some (angleStart row27688Pattern row27688Cuts (204526754952379, 204896190859312))) = box27688_2_start := by decide +kernel

private def box27688_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_2_start.bind (run row27688Orientation.signs 14 0x21303210805150832130321073a8b276438597b48054548121303210))).map Grid.toRows)
private def box27688_2_gram0_run0 : Option (Grid 12) := box27688_2_gram0_run0Rows.map Grid.ofRows
private theorem box27688_2_gram0_run0_eq : (box27688_2_start.bind (run row27688Orientation.signs 14 0x21303210805150832130321073a8b276438597b48054548121303210)) = box27688_2_gram0_run0 := by decide +kernel

private theorem box27688_2_gram0_run : box27688_2_start.bind (run row27688Orientation.signs 14 0x21303210805150832130321073a8b276438597b48054548121303210) = box27688_2_gram0_run0 :=
  box27688_2_gram0_run0_eq

private def box27688_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_2_gram0_run0 0 0 1 7 (-110324860391599) false).map Grid.toRows)
private def box27688_2_gram0_left : Option (Grid 12) := box27688_2_gram0_leftRows.map Grid.ofRows
private theorem box27688_2_gram0_left_eq : splitChild? row27688Orientation.signs box27688_2_gram0_run0 0 0 1 7 (-110324860391599) false = box27688_2_gram0_left := by decide +kernel

private def box27688_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_2_gram0_run0 0 0 1 7 (-110324860391599) true).map Grid.toRows)
private def box27688_2_gram0_right : Option (Grid 12) := box27688_2_gram0_rightRows.map Grid.ofRows
private theorem box27688_2_gram0_right_eq : splitChild? row27688Orientation.signs box27688_2_gram0_run0 0 0 1 7 (-110324860391599) true = box27688_2_gram0_right := by decide +kernel

private def box27688_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_2_gram0_left.bind (run row27688Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27688_2_gram1_run0 : Option (Grid 12) := box27688_2_gram1_run0Rows.map Grid.ofRows
private theorem box27688_2_gram1_run0_eq : (box27688_2_gram0_left.bind (run row27688Orientation.signs 1 0x7341)) = box27688_2_gram1_run0 := by decide +kernel

private theorem box27688_2_gram1_run : box27688_2_gram0_left.bind (run row27688Orientation.signs 1 0x7341) = box27688_2_gram1_run0 :=
  box27688_2_gram1_run0_eq

private def box27688_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_2_gram1_run0 0 0 3 7 (64803171834304) false).map Grid.toRows)
private def box27688_2_gram1_left : Option (Grid 12) := box27688_2_gram1_leftRows.map Grid.ofRows
private theorem box27688_2_gram1_left_eq : splitChild? row27688Orientation.signs box27688_2_gram1_run0 0 0 3 7 (64803171834304) false = box27688_2_gram1_left := by decide +kernel

private def box27688_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_2_gram1_run0 0 0 3 7 (64803171834304) true).map Grid.toRows)
private def box27688_2_gram1_right : Option (Grid 12) := box27688_2_gram1_rightRows.map Grid.ofRows
private theorem box27688_2_gram1_right_eq : splitChild? row27688Orientation.signs box27688_2_gram1_run0 0 0 3 7 (64803171834304) true = box27688_2_gram1_right := by decide +kernel

private theorem box27688_2_gram2_run : box27688_2_gram1_left.bind (run row27688Orientation.signs 0 0x0) = box27688_2_gram1_left :=
  run_from_zero row27688Orientation.signs 0 box27688_2_gram1_left

private def box27688_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_2_gram1_left 0 0 1 7 (-156989514496478) false).map Grid.toRows)
private def box27688_2_gram2_left : Option (Grid 12) := box27688_2_gram2_leftRows.map Grid.ofRows
private theorem box27688_2_gram2_left_eq : splitChild? row27688Orientation.signs box27688_2_gram1_left 0 0 1 7 (-156989514496478) false = box27688_2_gram2_left := by decide +kernel

private def box27688_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_2_gram1_left 0 0 1 7 (-156989514496478) true).map Grid.toRows)
private def box27688_2_gram2_right : Option (Grid 12) := box27688_2_gram2_rightRows.map Grid.ofRows
private theorem box27688_2_gram2_right_eq : splitChild? row27688Orientation.signs box27688_2_gram1_left 0 0 1 7 (-156989514496478) true = box27688_2_gram2_right := by decide +kernel

private def box27688_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_2_gram2_left.bind (run row27688Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27688_2_gram3_run0 : Option (Grid 12) := box27688_2_gram3_run0Rows.map Grid.ofRows
private theorem box27688_2_gram3_run0_eq : (box27688_2_gram2_left.bind (run row27688Orientation.signs 2 0x31203271)) = box27688_2_gram3_run0 := by decide +kernel

private theorem box27688_2_gram3_run : box27688_2_gram2_left.bind (run row27688Orientation.signs 2 0x31203271) = box27688_2_gram3_run0 :=
  box27688_2_gram3_run0_eq

def box27688_2_gram3 : Tree 12 := .close 2 0x31203271
private theorem box27688_2_gram3_checked : box27688_2_gram3.checkToFrom row27688Orientation.signs (fun _ => false) box27688_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box27688_2_gram3_run (by decide +kernel)

private theorem box27688_2_gram4_run : box27688_2_gram2_right.bind (run row27688Orientation.signs 0 0x0) = box27688_2_gram2_right :=
  run_from_zero row27688Orientation.signs 0 box27688_2_gram2_right

private def box27688_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_2_gram2_right 0 0 3 7 (40278350879095) false).map Grid.toRows)
private def box27688_2_gram4_left : Option (Grid 12) := box27688_2_gram4_leftRows.map Grid.ofRows
private theorem box27688_2_gram4_left_eq : splitChild? row27688Orientation.signs box27688_2_gram2_right 0 0 3 7 (40278350879095) false = box27688_2_gram4_left := by decide +kernel

private def box27688_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_2_gram2_right 0 0 3 7 (40278350879095) true).map Grid.toRows)
private def box27688_2_gram4_right : Option (Grid 12) := box27688_2_gram4_rightRows.map Grid.ofRows
private theorem box27688_2_gram4_right_eq : splitChild? row27688Orientation.signs box27688_2_gram2_right 0 0 3 7 (40278350879095) true = box27688_2_gram4_right := by decide +kernel

private def box27688_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_2_gram4_left.bind (run row27688Orientation.signs 1 0xa387))).map Grid.toRows)
private def box27688_2_gram5_run0 : Option (Grid 12) := box27688_2_gram5_run0Rows.map Grid.ofRows
private theorem box27688_2_gram5_run0_eq : (box27688_2_gram4_left.bind (run row27688Orientation.signs 1 0xa387)) = box27688_2_gram5_run0 := by decide +kernel

private theorem box27688_2_gram5_run : box27688_2_gram4_left.bind (run row27688Orientation.signs 1 0xa387) = box27688_2_gram5_run0 :=
  box27688_2_gram5_run0_eq

private def box27688_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_2_gram5_run0 0 0 1 7 (-133657187444039) false).map Grid.toRows)
private def box27688_2_gram5_left : Option (Grid 12) := box27688_2_gram5_leftRows.map Grid.ofRows
private theorem box27688_2_gram5_left_eq : splitChild? row27688Orientation.signs box27688_2_gram5_run0 0 0 1 7 (-133657187444039) false = box27688_2_gram5_left := by decide +kernel

private def box27688_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_2_gram5_run0 0 0 1 7 (-133657187444039) true).map Grid.toRows)
private def box27688_2_gram5_right : Option (Grid 12) := box27688_2_gram5_rightRows.map Grid.ofRows
private theorem box27688_2_gram5_right_eq : splitChild? row27688Orientation.signs box27688_2_gram5_run0 0 0 1 7 (-133657187444039) true = box27688_2_gram5_right := by decide +kernel

private def box27688_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_2_gram5_left.bind (run row27688Orientation.signs 24 0x52b6b2a5b265b5a352a353a2a3523210b39752b652a3b573b273974021303210b3979073974021303210217332717031))).map Grid.toRows)
private def box27688_2_gram6_run0 : Option (Grid 12) := box27688_2_gram6_run0Rows.map Grid.ofRows
private theorem box27688_2_gram6_run0_eq : (box27688_2_gram5_left.bind (run row27688Orientation.signs 24 0x52b6b2a5b265b5a352a353a2a3523210b39752b652a3b573b273974021303210b3979073974021303210217332717031)) = box27688_2_gram6_run0 := by decide +kernel

private theorem box27688_2_gram6_run : box27688_2_gram5_left.bind (run row27688Orientation.signs 24 0x52b6b2a5b265b5a352a353a2a3523210b39752b652a3b573b273974021303210b3979073974021303210217332717031) = box27688_2_gram6_run0 :=
  box27688_2_gram6_run0_eq

def box27688_2_gram6 : Tree 12 := .close 24 0x52b6b2a5b265b5a352a353a2a3523210b39752b652a3b573b273974021303210b3979073974021303210217332717031
private theorem box27688_2_gram6_checked : box27688_2_gram6.checkToFrom row27688Orientation.signs (fun _ => false) box27688_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box27688_2_gram6_run (by decide +kernel)

private def box27688_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_2_gram5_right.bind (run row27688Orientation.signs 5 0x97404031437175417031))).map Grid.toRows)
private def box27688_2_gram7_run0 : Option (Grid 12) := box27688_2_gram7_run0Rows.map Grid.ofRows
private theorem box27688_2_gram7_run0_eq : (box27688_2_gram5_right.bind (run row27688Orientation.signs 5 0x97404031437175417031)) = box27688_2_gram7_run0 := by decide +kernel

private theorem box27688_2_gram7_run : box27688_2_gram5_right.bind (run row27688Orientation.signs 5 0x97404031437175417031) = box27688_2_gram7_run0 :=
  box27688_2_gram7_run0_eq

private def box27688_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_2_gram7_run0 0 0 3 7 (28015940401490) false).map Grid.toRows)
private def box27688_2_gram7_left : Option (Grid 12) := box27688_2_gram7_leftRows.map Grid.ofRows
private theorem box27688_2_gram7_left_eq : splitChild? row27688Orientation.signs box27688_2_gram7_run0 0 0 3 7 (28015940401490) false = box27688_2_gram7_left := by decide +kernel

private def box27688_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_2_gram7_run0 0 0 3 7 (28015940401490) true).map Grid.toRows)
private def box27688_2_gram7_right : Option (Grid 12) := box27688_2_gram7_rightRows.map Grid.ofRows
private theorem box27688_2_gram7_right_eq : splitChild? row27688Orientation.signs box27688_2_gram7_run0 0 0 3 7 (28015940401490) true = box27688_2_gram7_right := by decide +kernel

private def box27688_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_2_gram7_left.bind (run row27688Orientation.signs 16 0xb2a5b265b5735273b39752b675a3b573b27332709740b397a387b37575a37031))).map Grid.toRows)
private def box27688_2_gram8_run0 : Option (Grid 12) := box27688_2_gram8_run0Rows.map Grid.ofRows
private theorem box27688_2_gram8_run0_eq : (box27688_2_gram7_left.bind (run row27688Orientation.signs 16 0xb2a5b265b5735273b39752b675a3b573b27332709740b397a387b37575a37031)) = box27688_2_gram8_run0 := by decide +kernel

private theorem box27688_2_gram8_run : box27688_2_gram7_left.bind (run row27688Orientation.signs 16 0xb2a5b265b5735273b39752b675a3b573b27332709740b397a387b37575a37031) = box27688_2_gram8_run0 :=
  box27688_2_gram8_run0_eq

def box27688_2_gram8 : Tree 12 := .close 16 0xb2a5b265b5735273b39752b675a3b573b27332709740b397a387b37575a37031
private theorem box27688_2_gram8_checked : box27688_2_gram8.checkToFrom row27688Orientation.signs (fun _ => false) box27688_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box27688_2_gram8_run (by decide +kernel)

private def box27688_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_2_gram7_right.bind (run row27688Orientation.signs 11 0xb973b753b397b37575a3b5739740b397a38775317031))).map Grid.toRows)
private def box27688_2_gram9_run0 : Option (Grid 12) := box27688_2_gram9_run0Rows.map Grid.ofRows
private theorem box27688_2_gram9_run0_eq : (box27688_2_gram7_right.bind (run row27688Orientation.signs 11 0xb973b753b397b37575a3b5739740b397a38775317031)) = box27688_2_gram9_run0 := by decide +kernel

private theorem box27688_2_gram9_run : box27688_2_gram7_right.bind (run row27688Orientation.signs 11 0xb973b753b397b37575a3b5739740b397a38775317031) = box27688_2_gram9_run0 :=
  box27688_2_gram9_run0_eq

def box27688_2_gram9 : Tree 12 := .close 11 0xb973b753b397b37575a3b5739740b397a38775317031
private theorem box27688_2_gram9_checked : box27688_2_gram9.checkToFrom row27688Orientation.signs (fun _ => false) box27688_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box27688_2_gram9_run (by decide +kernel)

def box27688_2_gram7 : Tree 12 := .split 5 0x97404031437175417031 3 7 (28015940401490) box27688_2_gram8 box27688_2_gram9
private theorem box27688_2_gram7_checked : box27688_2_gram7.checkToFrom row27688Orientation.signs (fun _ => false) box27688_2_gram5_right = true :=
  Tree.checkToFrom_split_eq box27688_2_gram7_run box27688_2_gram7_left_eq box27688_2_gram7_right_eq box27688_2_gram8_checked box27688_2_gram9_checked

def box27688_2_gram5 : Tree 12 := .split 1 0xa387 1 7 (-133657187444039) box27688_2_gram6 box27688_2_gram7
private theorem box27688_2_gram5_checked : box27688_2_gram5.checkToFrom row27688Orientation.signs (fun _ => false) box27688_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box27688_2_gram5_run box27688_2_gram5_left_eq box27688_2_gram5_right_eq box27688_2_gram6_checked box27688_2_gram7_checked

private def box27688_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_2_gram4_right.bind (run row27688Orientation.signs 3 0x75a3a3877531))).map Grid.toRows)
private def box27688_2_gram10_run0 : Option (Grid 12) := box27688_2_gram10_run0Rows.map Grid.ofRows
private theorem box27688_2_gram10_run0_eq : (box27688_2_gram4_right.bind (run row27688Orientation.signs 3 0x75a3a3877531)) = box27688_2_gram10_run0 := by decide +kernel

private theorem box27688_2_gram10_run : box27688_2_gram4_right.bind (run row27688Orientation.signs 3 0x75a3a3877531) = box27688_2_gram10_run0 :=
  box27688_2_gram10_run0_eq

def box27688_2_gram10 : Tree 12 := .close 3 0x75a3a3877531
private theorem box27688_2_gram10_checked : box27688_2_gram10.checkToFrom row27688Orientation.signs (fun _ => false) box27688_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box27688_2_gram10_run (by decide +kernel)

def box27688_2_gram4 : Tree 12 := .split 0 0x0 3 7 (40278350879095) box27688_2_gram5 box27688_2_gram10
private theorem box27688_2_gram4_checked : box27688_2_gram4.checkToFrom row27688Orientation.signs (fun _ => false) box27688_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box27688_2_gram4_run box27688_2_gram4_left_eq box27688_2_gram4_right_eq box27688_2_gram5_checked box27688_2_gram10_checked

def box27688_2_gram2 : Tree 12 := .split 0 0x0 1 7 (-156989514496478) box27688_2_gram3 box27688_2_gram4
private theorem box27688_2_gram2_checked : box27688_2_gram2.checkToFrom row27688Orientation.signs (fun _ => false) box27688_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box27688_2_gram2_run box27688_2_gram2_left_eq box27688_2_gram2_right_eq box27688_2_gram3_checked box27688_2_gram4_checked

private def box27688_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_2_gram1_right.bind (run row27688Orientation.signs 6 0x732073107083807332717031))).map Grid.toRows)
private def box27688_2_gram11_run0 : Option (Grid 12) := box27688_2_gram11_run0Rows.map Grid.ofRows
private theorem box27688_2_gram11_run0_eq : (box27688_2_gram1_right.bind (run row27688Orientation.signs 6 0x732073107083807332717031)) = box27688_2_gram11_run0 := by decide +kernel

private theorem box27688_2_gram11_run : box27688_2_gram1_right.bind (run row27688Orientation.signs 6 0x732073107083807332717031) = box27688_2_gram11_run0 :=
  box27688_2_gram11_run0_eq

def box27688_2_gram11 : Tree 12 := .close 6 0x732073107083807332717031
private theorem box27688_2_gram11_checked : box27688_2_gram11.checkToFrom row27688Orientation.signs (fun _ => false) box27688_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box27688_2_gram11_run (by decide +kernel)

def box27688_2_gram1 : Tree 12 := .split 1 0x7341 3 7 (64803171834304) box27688_2_gram2 box27688_2_gram11
private theorem box27688_2_gram1_checked : box27688_2_gram1.checkToFrom row27688Orientation.signs (fun _ => false) box27688_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27688_2_gram1_run box27688_2_gram1_left_eq box27688_2_gram1_right_eq box27688_2_gram2_checked box27688_2_gram11_checked

private def box27688_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_2_gram0_right.bind (run row27688Orientation.signs 1 0x7541))).map Grid.toRows)
private def box27688_2_gram12_run0 : Option (Grid 12) := box27688_2_gram12_run0Rows.map Grid.ofRows
private theorem box27688_2_gram12_run0_eq : (box27688_2_gram0_right.bind (run row27688Orientation.signs 1 0x7541)) = box27688_2_gram12_run0 := by decide +kernel

private theorem box27688_2_gram12_run : box27688_2_gram0_right.bind (run row27688Orientation.signs 1 0x7541) = box27688_2_gram12_run0 :=
  box27688_2_gram12_run0_eq

private def box27688_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_2_gram12_run0 0 0 3 7 (94421953301955) false).map Grid.toRows)
private def box27688_2_gram12_left : Option (Grid 12) := box27688_2_gram12_leftRows.map Grid.ofRows
private theorem box27688_2_gram12_left_eq : splitChild? row27688Orientation.signs box27688_2_gram12_run0 0 0 3 7 (94421953301955) false = box27688_2_gram12_left := by decide +kernel

private def box27688_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_2_gram12_run0 0 0 3 7 (94421953301955) true).map Grid.toRows)
private def box27688_2_gram12_right : Option (Grid 12) := box27688_2_gram12_rightRows.map Grid.ofRows
private theorem box27688_2_gram12_right_eq : splitChild? row27688Orientation.signs box27688_2_gram12_run0 0 0 3 7 (94421953301955) true = box27688_2_gram12_right := by decide +kernel

private theorem box27688_2_gram13_run : box27688_2_gram12_left.bind (run row27688Orientation.signs 0 0x0) = box27688_2_gram12_left :=
  run_from_zero row27688Orientation.signs 0 box27688_2_gram12_left

private def box27688_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_2_gram12_left 0 0 1 7 (-63039195157743) false).map Grid.toRows)
private def box27688_2_gram13_left : Option (Grid 12) := box27688_2_gram13_leftRows.map Grid.ofRows
private theorem box27688_2_gram13_left_eq : splitChild? row27688Orientation.signs box27688_2_gram12_left 0 0 1 7 (-63039195157743) false = box27688_2_gram13_left := by decide +kernel

private def box27688_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_2_gram12_left 0 0 1 7 (-63039195157743) true).map Grid.toRows)
private def box27688_2_gram13_right : Option (Grid 12) := box27688_2_gram13_rightRows.map Grid.ofRows
private theorem box27688_2_gram13_right_eq : splitChild? row27688Orientation.signs box27688_2_gram12_left 0 0 1 7 (-63039195157743) true = box27688_2_gram13_right := by decide +kernel

private theorem box27688_2_gram14_run : box27688_2_gram13_left.bind (run row27688Orientation.signs 0 0x0) = box27688_2_gram13_left :=
  run_from_zero row27688Orientation.signs 0 box27688_2_gram13_left

private def box27688_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_2_gram13_left 0 0 3 7 (55087741612920) false).map Grid.toRows)
private def box27688_2_gram14_left : Option (Grid 12) := box27688_2_gram14_leftRows.map Grid.ofRows
private theorem box27688_2_gram14_left_eq : splitChild? row27688Orientation.signs box27688_2_gram13_left 0 0 3 7 (55087741612920) false = box27688_2_gram14_left := by decide +kernel

private def box27688_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_2_gram13_left 0 0 3 7 (55087741612920) true).map Grid.toRows)
private def box27688_2_gram14_right : Option (Grid 12) := box27688_2_gram14_rightRows.map Grid.ofRows
private theorem box27688_2_gram14_right_eq : splitChild? row27688Orientation.signs box27688_2_gram13_left 0 0 3 7 (55087741612920) true = box27688_2_gram14_right := by decide +kernel

private theorem box27688_2_gram15_run : box27688_2_gram14_left.bind (run row27688Orientation.signs 0 0x0) = box27688_2_gram14_left :=
  run_from_zero row27688Orientation.signs 0 box27688_2_gram14_left

private def box27688_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_2_gram14_left 0 0 1 7 (-86682027774671) false).map Grid.toRows)
private def box27688_2_gram15_left : Option (Grid 12) := box27688_2_gram15_leftRows.map Grid.ofRows
private theorem box27688_2_gram15_left_eq : splitChild? row27688Orientation.signs box27688_2_gram14_left 0 0 1 7 (-86682027774671) false = box27688_2_gram15_left := by decide +kernel

private def box27688_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_2_gram14_left 0 0 1 7 (-86682027774671) true).map Grid.toRows)
private def box27688_2_gram15_right : Option (Grid 12) := box27688_2_gram15_rightRows.map Grid.ofRows
private theorem box27688_2_gram15_right_eq : splitChild? row27688Orientation.signs box27688_2_gram14_left 0 0 1 7 (-86682027774671) true = box27688_2_gram15_right := by decide +kernel

private theorem box27688_2_gram16_run : box27688_2_gram15_left.bind (run row27688Orientation.signs 0 0x0) = box27688_2_gram15_left :=
  run_from_zero row27688Orientation.signs 0 box27688_2_gram15_left

private def box27688_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_2_gram15_left 0 0 3 7 (35420635768403) false).map Grid.toRows)
private def box27688_2_gram16_left : Option (Grid 12) := box27688_2_gram16_leftRows.map Grid.ofRows
private theorem box27688_2_gram16_left_eq : splitChild? row27688Orientation.signs box27688_2_gram15_left 0 0 3 7 (35420635768403) false = box27688_2_gram16_left := by decide +kernel

private def box27688_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_2_gram15_left 0 0 3 7 (35420635768403) true).map Grid.toRows)
private def box27688_2_gram16_right : Option (Grid 12) := box27688_2_gram16_rightRows.map Grid.ofRows
private theorem box27688_2_gram16_right_eq : splitChild? row27688Orientation.signs box27688_2_gram15_left 0 0 3 7 (35420635768403) true = box27688_2_gram16_right := by decide +kernel

private def box27688_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_2_gram16_left.bind (run row27688Orientation.signs 3 0x758175a3a387))).map Grid.toRows)
private def box27688_2_gram17_run0 : Option (Grid 12) := box27688_2_gram17_run0Rows.map Grid.ofRows
private theorem box27688_2_gram17_run0_eq : (box27688_2_gram16_left.bind (run row27688Orientation.signs 3 0x758175a3a387)) = box27688_2_gram17_run0 := by decide +kernel

private theorem box27688_2_gram17_run : box27688_2_gram16_left.bind (run row27688Orientation.signs 3 0x758175a3a387) = box27688_2_gram17_run0 :=
  box27688_2_gram17_run0_eq

private def box27688_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_2_gram17_run0 0 0 1 7 (-98503444083135) false).map Grid.toRows)
private def box27688_2_gram17_left : Option (Grid 12) := box27688_2_gram17_leftRows.map Grid.ofRows
private theorem box27688_2_gram17_left_eq : splitChild? row27688Orientation.signs box27688_2_gram17_run0 0 0 1 7 (-98503444083135) false = box27688_2_gram17_left := by decide +kernel

private def box27688_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_2_gram17_run0 0 0 1 7 (-98503444083135) true).map Grid.toRows)
private def box27688_2_gram17_right : Option (Grid 12) := box27688_2_gram17_rightRows.map Grid.ofRows
private theorem box27688_2_gram17_right_eq : splitChild? row27688Orientation.signs box27688_2_gram17_run0 0 0 1 7 (-98503444083135) true = box27688_2_gram17_right := by decide +kernel

private def box27688_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_2_gram17_left.bind (run row27688Orientation.signs 10 0x52b6b573b273b397974052734031327043717031))).map Grid.toRows)
private def box27688_2_gram18_run0 : Option (Grid 12) := box27688_2_gram18_run0Rows.map Grid.ofRows
private theorem box27688_2_gram18_run0_eq : (box27688_2_gram17_left.bind (run row27688Orientation.signs 10 0x52b6b573b273b397974052734031327043717031)) = box27688_2_gram18_run0 := by decide +kernel

private theorem box27688_2_gram18_run : box27688_2_gram17_left.bind (run row27688Orientation.signs 10 0x52b6b573b273b397974052734031327043717031) = box27688_2_gram18_run0 :=
  box27688_2_gram18_run0_eq

def box27688_2_gram18 : Tree 12 := .close 10 0x52b6b573b273b397974052734031327043717031
private theorem box27688_2_gram18_checked : box27688_2_gram18.checkToFrom row27688Orientation.signs (fun _ => false) box27688_2_gram17_left = true :=
  Tree.checkToFrom_close_eq box27688_2_gram18_run (by decide +kernel)

private def box27688_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_2_gram17_right.bind (run row27688Orientation.signs 14 0xa94097409140b375b175b573a4714031a187a087a073758143717031))).map Grid.toRows)
private def box27688_2_gram19_run0 : Option (Grid 12) := box27688_2_gram19_run0Rows.map Grid.ofRows
private theorem box27688_2_gram19_run0_eq : (box27688_2_gram17_right.bind (run row27688Orientation.signs 14 0xa94097409140b375b175b573a4714031a187a087a073758143717031)) = box27688_2_gram19_run0 := by decide +kernel

private theorem box27688_2_gram19_run : box27688_2_gram17_right.bind (run row27688Orientation.signs 14 0xa94097409140b375b175b573a4714031a187a087a073758143717031) = box27688_2_gram19_run0 :=
  box27688_2_gram19_run0_eq

private def box27688_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_2_gram19_run0 0 0 3 7 (25587082846144) false).map Grid.toRows)
private def box27688_2_gram19_left : Option (Grid 12) := box27688_2_gram19_leftRows.map Grid.ofRows
private theorem box27688_2_gram19_left_eq : splitChild? row27688Orientation.signs box27688_2_gram19_run0 0 0 3 7 (25587082846144) false = box27688_2_gram19_left := by decide +kernel

private def box27688_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_2_gram19_run0 0 0 3 7 (25587082846144) true).map Grid.toRows)
private def box27688_2_gram19_right : Option (Grid 12) := box27688_2_gram19_rightRows.map Grid.ofRows
private theorem box27688_2_gram19_right_eq : splitChild? row27688Orientation.signs box27688_2_gram19_run0 0 0 3 7 (25587082846144) true = box27688_2_gram19_right := by decide +kernel

private def box27688_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_2_gram19_left.bind (run row27688Orientation.signs 15 0xa152a28752b6b273827352732173b5713270b197b1a5b173914343717031))).map Grid.toRows)
private def box27688_2_gram20_run0 : Option (Grid 12) := box27688_2_gram20_run0Rows.map Grid.ofRows
private theorem box27688_2_gram20_run0_eq : (box27688_2_gram19_left.bind (run row27688Orientation.signs 15 0xa152a28752b6b273827352732173b5713270b197b1a5b173914343717031)) = box27688_2_gram20_run0 := by decide +kernel

private theorem box27688_2_gram20_run : box27688_2_gram19_left.bind (run row27688Orientation.signs 15 0xa152a28752b6b273827352732173b5713270b197b1a5b173914343717031) = box27688_2_gram20_run0 :=
  box27688_2_gram20_run0_eq

def box27688_2_gram20 : Tree 12 := .close 15 0xa152a28752b6b273827352732173b5713270b197b1a5b173914343717031
private theorem box27688_2_gram20_checked : box27688_2_gram20.checkToFrom row27688Orientation.signs (fun _ => false) box27688_2_gram19_left = true :=
  Tree.checkToFrom_close_eq box27688_2_gram20_run (by decide +kernel)

private def box27688_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_2_gram19_right.bind (run row27688Orientation.signs 11 0x52b652a3b573b273a27375813270b3a9a38781737031))).map Grid.toRows)
private def box27688_2_gram21_run0 : Option (Grid 12) := box27688_2_gram21_run0Rows.map Grid.ofRows
private theorem box27688_2_gram21_run0_eq : (box27688_2_gram19_right.bind (run row27688Orientation.signs 11 0x52b652a3b573b273a27375813270b3a9a38781737031)) = box27688_2_gram21_run0 := by decide +kernel

private theorem box27688_2_gram21_run : box27688_2_gram19_right.bind (run row27688Orientation.signs 11 0x52b652a3b573b273a27375813270b3a9a38781737031) = box27688_2_gram21_run0 :=
  box27688_2_gram21_run0_eq

def box27688_2_gram21 : Tree 12 := .close 11 0x52b652a3b573b273a27375813270b3a9a38781737031
private theorem box27688_2_gram21_checked : box27688_2_gram21.checkToFrom row27688Orientation.signs (fun _ => false) box27688_2_gram19_right = true :=
  Tree.checkToFrom_close_eq box27688_2_gram21_run (by decide +kernel)

def box27688_2_gram19 : Tree 12 := .split 14 0xa94097409140b375b175b573a4714031a187a087a073758143717031 3 7 (25587082846144) box27688_2_gram20 box27688_2_gram21
private theorem box27688_2_gram19_checked : box27688_2_gram19.checkToFrom row27688Orientation.signs (fun _ => false) box27688_2_gram17_right = true :=
  Tree.checkToFrom_split_eq box27688_2_gram19_run box27688_2_gram19_left_eq box27688_2_gram19_right_eq box27688_2_gram20_checked box27688_2_gram21_checked

def box27688_2_gram17 : Tree 12 := .split 3 0x758175a3a387 1 7 (-98503444083135) box27688_2_gram18 box27688_2_gram19
private theorem box27688_2_gram17_checked : box27688_2_gram17.checkToFrom row27688Orientation.signs (fun _ => false) box27688_2_gram16_left = true :=
  Tree.checkToFrom_split_eq box27688_2_gram17_run box27688_2_gram17_left_eq box27688_2_gram17_right_eq box27688_2_gram18_checked box27688_2_gram19_checked

private def box27688_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_2_gram16_right.bind (run row27688Orientation.signs 11 0x7543543143b9b475b375b5735471b3a975a3a973a387))).map Grid.toRows)
private def box27688_2_gram22_run0 : Option (Grid 12) := box27688_2_gram22_run0Rows.map Grid.ofRows
private theorem box27688_2_gram22_run0_eq : (box27688_2_gram16_right.bind (run row27688Orientation.signs 11 0x7543543143b9b475b375b5735471b3a975a3a973a387)) = box27688_2_gram22_run0 := by decide +kernel

private theorem box27688_2_gram22_run : box27688_2_gram16_right.bind (run row27688Orientation.signs 11 0x7543543143b9b475b375b5735471b3a975a3a973a387) = box27688_2_gram22_run0 :=
  box27688_2_gram22_run0_eq

def box27688_2_gram22 : Tree 12 := .close 11 0x7543543143b9b475b375b5735471b3a975a3a973a387
private theorem box27688_2_gram22_checked : box27688_2_gram22.checkToFrom row27688Orientation.signs (fun _ => false) box27688_2_gram16_right = true :=
  Tree.checkToFrom_close_eq box27688_2_gram22_run (by decide +kernel)

def box27688_2_gram16 : Tree 12 := .split 0 0x0 3 7 (35420635768403) box27688_2_gram17 box27688_2_gram22
private theorem box27688_2_gram16_checked : box27688_2_gram16.checkToFrom row27688Orientation.signs (fun _ => false) box27688_2_gram15_left = true :=
  Tree.checkToFrom_split_eq box27688_2_gram16_run box27688_2_gram16_left_eq box27688_2_gram16_right_eq box27688_2_gram17_checked box27688_2_gram22_checked

private def box27688_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_2_gram15_right.bind (run row27688Orientation.signs 2 0x75817541))).map Grid.toRows)
private def box27688_2_gram23_run0 : Option (Grid 12) := box27688_2_gram23_run0Rows.map Grid.ofRows
private theorem box27688_2_gram23_run0_eq : (box27688_2_gram15_right.bind (run row27688Orientation.signs 2 0x75817541)) = box27688_2_gram23_run0 := by decide +kernel

private theorem box27688_2_gram23_run : box27688_2_gram15_right.bind (run row27688Orientation.signs 2 0x75817541) = box27688_2_gram23_run0 :=
  box27688_2_gram23_run0_eq

private def box27688_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_2_gram23_run0 0 0 3 7 (35420635768403) false).map Grid.toRows)
private def box27688_2_gram23_left : Option (Grid 12) := box27688_2_gram23_leftRows.map Grid.ofRows
private theorem box27688_2_gram23_left_eq : splitChild? row27688Orientation.signs box27688_2_gram23_run0 0 0 3 7 (35420635768403) false = box27688_2_gram23_left := by decide +kernel

private def box27688_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_2_gram23_run0 0 0 3 7 (35420635768403) true).map Grid.toRows)
private def box27688_2_gram23_right : Option (Grid 12) := box27688_2_gram23_rightRows.map Grid.ofRows
private theorem box27688_2_gram23_right_eq : splitChild? row27688Orientation.signs box27688_2_gram23_run0 0 0 3 7 (35420635768403) true = box27688_2_gram23_right := by decide +kernel

private def box27688_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_2_gram23_left.bind (run row27688Orientation.signs 9 0x403143b9b375b0a7a0878073537143717031))).map Grid.toRows)
private def box27688_2_gram24_run0 : Option (Grid 12) := box27688_2_gram24_run0Rows.map Grid.ofRows
private theorem box27688_2_gram24_run0_eq : (box27688_2_gram23_left.bind (run row27688Orientation.signs 9 0x403143b9b375b0a7a0878073537143717031)) = box27688_2_gram24_run0 := by decide +kernel

private theorem box27688_2_gram24_run : box27688_2_gram23_left.bind (run row27688Orientation.signs 9 0x403143b9b375b0a7a0878073537143717031) = box27688_2_gram24_run0 :=
  box27688_2_gram24_run0_eq

private def box27688_2_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_2_gram24_run0 0 0 1 7 (-74860611466207) false).map Grid.toRows)
private def box27688_2_gram24_left : Option (Grid 12) := box27688_2_gram24_leftRows.map Grid.ofRows
private theorem box27688_2_gram24_left_eq : splitChild? row27688Orientation.signs box27688_2_gram24_run0 0 0 1 7 (-74860611466207) false = box27688_2_gram24_left := by decide +kernel

private def box27688_2_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_2_gram24_run0 0 0 1 7 (-74860611466207) true).map Grid.toRows)
private def box27688_2_gram24_right : Option (Grid 12) := box27688_2_gram24_rightRows.map Grid.ofRows
private theorem box27688_2_gram24_right_eq : splitChild? row27688Orientation.signs box27688_2_gram24_run0 0 0 1 7 (-74860611466207) true = box27688_2_gram24_right := by decide +kernel

private def box27688_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_2_gram24_left.bind (run row27688Orientation.signs 25 0x753275a15371a18752b671a5a175b573b273753252b6b394b2735273b490327043b9a187b375b493b573b073537143717031))).map Grid.toRows)
private def box27688_2_gram25_run0 : Option (Grid 12) := box27688_2_gram25_run0Rows.map Grid.ofRows
private theorem box27688_2_gram25_run0_eq : (box27688_2_gram24_left.bind (run row27688Orientation.signs 25 0x753275a15371a18752b671a5a175b573b273753252b6b394b2735273b490327043b9a187b375b493b573b073537143717031)) = box27688_2_gram25_run0 := by decide +kernel

private theorem box27688_2_gram25_run : box27688_2_gram24_left.bind (run row27688Orientation.signs 25 0x753275a15371a18752b671a5a175b573b273753252b6b394b2735273b490327043b9a187b375b493b573b073537143717031) = box27688_2_gram25_run0 :=
  box27688_2_gram25_run0_eq

def box27688_2_gram25 : Tree 12 := .close 25 0x753275a15371a18752b671a5a175b573b273753252b6b394b2735273b490327043b9a187b375b493b573b073537143717031
private theorem box27688_2_gram25_checked : box27688_2_gram25.checkToFrom row27688Orientation.signs (fun _ => false) box27688_2_gram24_left = true :=
  Tree.checkToFrom_close_eq box27688_2_gram25_run (by decide +kernel)

private def box27688_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_2_gram24_right.bind (run row27688Orientation.signs 8 0x52b6b573b27352735371327075817031))).map Grid.toRows)
private def box27688_2_gram26_run0 : Option (Grid 12) := box27688_2_gram26_run0Rows.map Grid.ofRows
private theorem box27688_2_gram26_run0_eq : (box27688_2_gram24_right.bind (run row27688Orientation.signs 8 0x52b6b573b27352735371327075817031)) = box27688_2_gram26_run0 := by decide +kernel

private theorem box27688_2_gram26_run : box27688_2_gram24_right.bind (run row27688Orientation.signs 8 0x52b6b573b27352735371327075817031) = box27688_2_gram26_run0 :=
  box27688_2_gram26_run0_eq

def box27688_2_gram26 : Tree 12 := .close 8 0x52b6b573b27352735371327075817031
private theorem box27688_2_gram26_checked : box27688_2_gram26.checkToFrom row27688Orientation.signs (fun _ => false) box27688_2_gram24_right = true :=
  Tree.checkToFrom_close_eq box27688_2_gram26_run (by decide +kernel)

def box27688_2_gram24 : Tree 12 := .split 9 0x403143b9b375b0a7a0878073537143717031 1 7 (-74860611466207) box27688_2_gram25 box27688_2_gram26
private theorem box27688_2_gram24_checked : box27688_2_gram24.checkToFrom row27688Orientation.signs (fun _ => false) box27688_2_gram23_left = true :=
  Tree.checkToFrom_split_eq box27688_2_gram24_run box27688_2_gram24_left_eq box27688_2_gram24_right_eq box27688_2_gram25_checked box27688_2_gram26_checked

private def box27688_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_2_gram23_right.bind (run row27688Orientation.signs 11 0x735252b6b573b273b3a9b37575a3a9733270a3877031))).map Grid.toRows)
private def box27688_2_gram27_run0 : Option (Grid 12) := box27688_2_gram27_run0Rows.map Grid.ofRows
private theorem box27688_2_gram27_run0_eq : (box27688_2_gram23_right.bind (run row27688Orientation.signs 11 0x735252b6b573b273b3a9b37575a3a9733270a3877031)) = box27688_2_gram27_run0 := by decide +kernel

private theorem box27688_2_gram27_run : box27688_2_gram23_right.bind (run row27688Orientation.signs 11 0x735252b6b573b273b3a9b37575a3a9733270a3877031) = box27688_2_gram27_run0 :=
  box27688_2_gram27_run0_eq

def box27688_2_gram27 : Tree 12 := .close 11 0x735252b6b573b273b3a9b37575a3a9733270a3877031
private theorem box27688_2_gram27_checked : box27688_2_gram27.checkToFrom row27688Orientation.signs (fun _ => false) box27688_2_gram23_right = true :=
  Tree.checkToFrom_close_eq box27688_2_gram27_run (by decide +kernel)

def box27688_2_gram23 : Tree 12 := .split 2 0x75817541 3 7 (35420635768403) box27688_2_gram24 box27688_2_gram27
private theorem box27688_2_gram23_checked : box27688_2_gram23.checkToFrom row27688Orientation.signs (fun _ => false) box27688_2_gram15_right = true :=
  Tree.checkToFrom_split_eq box27688_2_gram23_run box27688_2_gram23_left_eq box27688_2_gram23_right_eq box27688_2_gram24_checked box27688_2_gram27_checked

def box27688_2_gram15 : Tree 12 := .split 0 0x0 1 7 (-86682027774671) box27688_2_gram16 box27688_2_gram23
private theorem box27688_2_gram15_checked : box27688_2_gram15.checkToFrom row27688Orientation.signs (fun _ => false) box27688_2_gram14_left = true :=
  Tree.checkToFrom_split_eq box27688_2_gram15_run box27688_2_gram15_left_eq box27688_2_gram15_right_eq box27688_2_gram16_checked box27688_2_gram23_checked

private def box27688_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_2_gram14_right.bind (run row27688Orientation.signs 5 0x75835387738575a3a387))).map Grid.toRows)
private def box27688_2_gram28_run0 : Option (Grid 12) := box27688_2_gram28_run0Rows.map Grid.ofRows
private theorem box27688_2_gram28_run0_eq : (box27688_2_gram14_right.bind (run row27688Orientation.signs 5 0x75835387738575a3a387)) = box27688_2_gram28_run0 := by decide +kernel

private theorem box27688_2_gram28_run : box27688_2_gram14_right.bind (run row27688Orientation.signs 5 0x75835387738575a3a387) = box27688_2_gram28_run0 :=
  box27688_2_gram28_run0_eq

def box27688_2_gram28 : Tree 12 := .close 5 0x75835387738575a3a387
private theorem box27688_2_gram28_checked : box27688_2_gram28.checkToFrom row27688Orientation.signs (fun _ => false) box27688_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box27688_2_gram28_run (by decide +kernel)

def box27688_2_gram14 : Tree 12 := .split 0 0x0 3 7 (55087741612920) box27688_2_gram15 box27688_2_gram28
private theorem box27688_2_gram14_checked : box27688_2_gram14.checkToFrom row27688Orientation.signs (fun _ => false) box27688_2_gram13_left = true :=
  Tree.checkToFrom_split_eq box27688_2_gram14_run box27688_2_gram14_left_eq box27688_2_gram14_right_eq box27688_2_gram15_checked box27688_2_gram28_checked

private def box27688_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_2_gram13_right.bind (run row27688Orientation.signs 32 0xb753b372b562b7325371b2712130321021b7b1a7a18773857185b26552737532537121303210b5a821b7b1a7a18752b6b8a57385b2655273857153713270b5a852b6b8a573857185b871857153717051b5a7b1a7a18773857185b175b174758185717541))).map Grid.toRows)
private def box27688_2_gram29_run0 : Option (Grid 12) := box27688_2_gram29_run0Rows.map Grid.ofRows
private theorem box27688_2_gram29_run0_eq : (box27688_2_gram13_right.bind (run row27688Orientation.signs 32 0xb753b372b562b7325371b2712130321021b7b1a7a18773857185b26552737532537121303210b5a821b7b1a7a18752b6b8a57385b2655273857153713270b5a852b6b8a573857185b871857153717051b5a7b1a7a18773857185b175b174758185717541)) = box27688_2_gram29_run0 := by decide +kernel

private def box27688_2_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_2_gram29_run0.bind (run row27688Orientation.signs 18 0xb753b372b562b7325371b2712130321021b7b1a7a18773857185b2655273753253712130))).map Grid.toRows)
private def box27688_2_gram29_run32 : Option (Grid 12) := box27688_2_gram29_run32Rows.map Grid.ofRows
private theorem box27688_2_gram29_run32_eq : (box27688_2_gram29_run0.bind (run row27688Orientation.signs 18 0xb753b372b562b7325371b2712130321021b7b1a7a18773857185b2655273753253712130)) = box27688_2_gram29_run32 := by decide +kernel

private theorem box27688_2_gram29_run : box27688_2_gram13_right.bind (run row27688Orientation.signs 50 0xb753b372b562b7325371b2712130321021b7b1a7a18773857185b26552737532537121303210b5a821b7b1a7a18752b6b8a57385b2655273857153713270b5a852b6b8a573857185b871857153717051b5a7b1a7a18773857185b175b174758185717541) = box27688_2_gram29_run32 :=
  run_from_eq row27688Orientation.signs 32 18 0xb753b372b562b7325371b2712130321021b7b1a7a18773857185b26552737532537121303210b5a821b7b1a7a18752b6b8a57385b2655273857153713270b5a852b6b8a573857185b871857153717051b5a7b1a7a18773857185b175b174758185717541 box27688_2_gram29_run0_eq (box27688_2_gram29_run32_eq)

def box27688_2_gram29 : Tree 12 := .close 50 0xb753b372b562b7325371b2712130321021b7b1a7a18773857185b26552737532537121303210b5a821b7b1a7a18752b6b8a57385b2655273857153713270b5a852b6b8a573857185b871857153717051b5a7b1a7a18773857185b175b174758185717541
private theorem box27688_2_gram29_checked : box27688_2_gram29.checkToFrom row27688Orientation.signs (fun _ => false) box27688_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box27688_2_gram29_run (by decide +kernel)

def box27688_2_gram13 : Tree 12 := .split 0 0x0 1 7 (-63039195157743) box27688_2_gram14 box27688_2_gram29
private theorem box27688_2_gram13_checked : box27688_2_gram13.checkToFrom row27688Orientation.signs (fun _ => false) box27688_2_gram12_left = true :=
  Tree.checkToFrom_split_eq box27688_2_gram13_run box27688_2_gram13_left_eq box27688_2_gram13_right_eq box27688_2_gram14_checked box27688_2_gram29_checked

private def box27688_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_2_gram12_right.bind (run row27688Orientation.signs 7 0x721071a8a187a175715475837083))).map Grid.toRows)
private def box27688_2_gram30_run0 : Option (Grid 12) := box27688_2_gram30_run0Rows.map Grid.ofRows
private theorem box27688_2_gram30_run0_eq : (box27688_2_gram12_right.bind (run row27688Orientation.signs 7 0x721071a8a187a175715475837083)) = box27688_2_gram30_run0 := by decide +kernel

private theorem box27688_2_gram30_run : box27688_2_gram12_right.bind (run row27688Orientation.signs 7 0x721071a8a187a175715475837083) = box27688_2_gram30_run0 :=
  box27688_2_gram30_run0_eq

def box27688_2_gram30 : Tree 12 := .close 7 0x721071a8a187a175715475837083
private theorem box27688_2_gram30_checked : box27688_2_gram30.checkToFrom row27688Orientation.signs (fun _ => false) box27688_2_gram12_right = true :=
  Tree.checkToFrom_close_eq box27688_2_gram30_run (by decide +kernel)

def box27688_2_gram12 : Tree 12 := .split 1 0x7541 3 7 (94421953301955) box27688_2_gram13 box27688_2_gram30
private theorem box27688_2_gram12_checked : box27688_2_gram12.checkToFrom row27688Orientation.signs (fun _ => false) box27688_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27688_2_gram12_run box27688_2_gram12_left_eq box27688_2_gram12_right_eq box27688_2_gram13_checked box27688_2_gram30_checked

def box27688_2_gram0 : Tree 12 := .split 14 0x21303210805150832130321073a8b276438597b48054548121303210 1 7 (-110324860391599) box27688_2_gram1 box27688_2_gram12
private theorem box27688_2_gram0_checked : box27688_2_gram0.checkToFrom row27688Orientation.signs (fun _ => false) box27688_2_start = true :=
  Tree.checkToFrom_split_eq box27688_2_gram0_run box27688_2_gram0_left_eq box27688_2_gram0_right_eq box27688_2_gram1_checked box27688_2_gram12_checked

def box27688_2 : CoherenceTree 12 := .box box27688_2_gram0

theorem box27688_2_checked : box27688_2.withAngles row27688Pattern row27688Orientation.signs row27688Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27688Pattern) (s := row27688Orientation.signs) (cuts := row27688Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27688_2_gram0)
    box27688_2_start_eq box27688_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
