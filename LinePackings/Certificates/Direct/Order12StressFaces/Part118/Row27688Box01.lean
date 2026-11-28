module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27688 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27688_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27688Pattern row27688Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box27688_1_start : Option (Grid 12) := box27688_1_startRows.map Grid.ofRows
private theorem box27688_1_start_eq : (some (angleStart row27688Pattern row27688Cuts (204157319045446, 204526754952379))) = box27688_1_start := by decide +kernel

private def box27688_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_1_start.bind (run row27688Orientation.signs 8 0x8051508373a8b276438597b480545481))).map Grid.toRows)
private def box27688_1_gram0_run0 : Option (Grid 12) := box27688_1_gram0_run0Rows.map Grid.ofRows
private theorem box27688_1_gram0_run0_eq : (box27688_1_start.bind (run row27688Orientation.signs 8 0x8051508373a8b276438597b480545481)) = box27688_1_gram0_run0 := by decide +kernel

private theorem box27688_1_gram0_run : box27688_1_start.bind (run row27688Orientation.signs 8 0x8051508373a8b276438597b480545481) = box27688_1_gram0_run0 :=
  box27688_1_gram0_run0_eq

private def box27688_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_1_gram0_run0 0 0 1 7 (-109603744591010) false).map Grid.toRows)
private def box27688_1_gram0_left : Option (Grid 12) := box27688_1_gram0_leftRows.map Grid.ofRows
private theorem box27688_1_gram0_left_eq : splitChild? row27688Orientation.signs box27688_1_gram0_run0 0 0 1 7 (-109603744591010) false = box27688_1_gram0_left := by decide +kernel

private def box27688_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_1_gram0_run0 0 0 1 7 (-109603744591010) true).map Grid.toRows)
private def box27688_1_gram0_right : Option (Grid 12) := box27688_1_gram0_rightRows.map Grid.ofRows
private theorem box27688_1_gram0_right_eq : splitChild? row27688Orientation.signs box27688_1_gram0_run0 0 0 1 7 (-109603744591010) true = box27688_1_gram0_right := by decide +kernel

private def box27688_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_1_gram0_left.bind (run row27688Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27688_1_gram1_run0 : Option (Grid 12) := box27688_1_gram1_run0Rows.map Grid.ofRows
private theorem box27688_1_gram1_run0_eq : (box27688_1_gram0_left.bind (run row27688Orientation.signs 1 0x7341)) = box27688_1_gram1_run0 := by decide +kernel

private theorem box27688_1_gram1_run : box27688_1_gram0_left.bind (run row27688Orientation.signs 1 0x7341) = box27688_1_gram1_run0 :=
  box27688_1_gram1_run0_eq

private def box27688_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_1_gram1_run0 0 0 3 7 (62910071649523) false).map Grid.toRows)
private def box27688_1_gram1_left : Option (Grid 12) := box27688_1_gram1_leftRows.map Grid.ofRows
private theorem box27688_1_gram1_left_eq : splitChild? row27688Orientation.signs box27688_1_gram1_run0 0 0 3 7 (62910071649523) false = box27688_1_gram1_left := by decide +kernel

private def box27688_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_1_gram1_run0 0 0 3 7 (62910071649523) true).map Grid.toRows)
private def box27688_1_gram1_right : Option (Grid 12) := box27688_1_gram1_rightRows.map Grid.ofRows
private theorem box27688_1_gram1_right_eq : splitChild? row27688Orientation.signs box27688_1_gram1_run0 0 0 3 7 (62910071649523) true = box27688_1_gram1_right := by decide +kernel

private theorem box27688_1_gram2_run : box27688_1_gram1_left.bind (run row27688Orientation.signs 0 0x0) = box27688_1_gram1_left :=
  run_from_zero row27688Orientation.signs 0 box27688_1_gram1_left

private def box27688_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_1_gram1_left 0 0 1 7 (-157065249771695) false).map Grid.toRows)
private def box27688_1_gram2_left : Option (Grid 12) := box27688_1_gram2_leftRows.map Grid.ofRows
private theorem box27688_1_gram2_left_eq : splitChild? row27688Orientation.signs box27688_1_gram1_left 0 0 1 7 (-157065249771695) false = box27688_1_gram2_left := by decide +kernel

private def box27688_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_1_gram1_left 0 0 1 7 (-157065249771695) true).map Grid.toRows)
private def box27688_1_gram2_right : Option (Grid 12) := box27688_1_gram2_rightRows.map Grid.ofRows
private theorem box27688_1_gram2_right_eq : splitChild? row27688Orientation.signs box27688_1_gram1_left 0 0 1 7 (-157065249771695) true = box27688_1_gram2_right := by decide +kernel

private def box27688_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_1_gram2_left.bind (run row27688Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27688_1_gram3_run0 : Option (Grid 12) := box27688_1_gram3_run0Rows.map Grid.ofRows
private theorem box27688_1_gram3_run0_eq : (box27688_1_gram2_left.bind (run row27688Orientation.signs 2 0x31203271)) = box27688_1_gram3_run0 := by decide +kernel

private theorem box27688_1_gram3_run : box27688_1_gram2_left.bind (run row27688Orientation.signs 2 0x31203271) = box27688_1_gram3_run0 :=
  box27688_1_gram3_run0_eq

def box27688_1_gram3 : Tree 12 := .close 2 0x31203271
private theorem box27688_1_gram3_checked : box27688_1_gram3.checkToFrom row27688Orientation.signs (fun _ => false) box27688_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box27688_1_gram3_run (by decide +kernel)

private theorem box27688_1_gram4_run : box27688_1_gram2_right.bind (run row27688Orientation.signs 0 0x0) = box27688_1_gram2_right :=
  run_from_zero row27688Orientation.signs 0 box27688_1_gram2_right

private def box27688_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_1_gram2_right 0 0 3 7 (38795402939581) false).map Grid.toRows)
private def box27688_1_gram4_left : Option (Grid 12) := box27688_1_gram4_leftRows.map Grid.ofRows
private theorem box27688_1_gram4_left_eq : splitChild? row27688Orientation.signs box27688_1_gram2_right 0 0 3 7 (38795402939581) false = box27688_1_gram4_left := by decide +kernel

private def box27688_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_1_gram2_right 0 0 3 7 (38795402939581) true).map Grid.toRows)
private def box27688_1_gram4_right : Option (Grid 12) := box27688_1_gram4_rightRows.map Grid.ofRows
private theorem box27688_1_gram4_right_eq : splitChild? row27688Orientation.signs box27688_1_gram2_right 0 0 3 7 (38795402939581) true = box27688_1_gram4_right := by decide +kernel

private def box27688_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_1_gram4_left.bind (run row27688Orientation.signs 1 0xa387))).map Grid.toRows)
private def box27688_1_gram5_run0 : Option (Grid 12) := box27688_1_gram5_run0Rows.map Grid.ofRows
private theorem box27688_1_gram5_run0_eq : (box27688_1_gram4_left.bind (run row27688Orientation.signs 1 0xa387)) = box27688_1_gram5_run0 := by decide +kernel

private theorem box27688_1_gram5_run : box27688_1_gram4_left.bind (run row27688Orientation.signs 1 0xa387) = box27688_1_gram5_run0 :=
  box27688_1_gram5_run0_eq

private def box27688_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_1_gram5_run0 0 0 1 7 (-133334497181353) false).map Grid.toRows)
private def box27688_1_gram5_left : Option (Grid 12) := box27688_1_gram5_leftRows.map Grid.ofRows
private theorem box27688_1_gram5_left_eq : splitChild? row27688Orientation.signs box27688_1_gram5_run0 0 0 1 7 (-133334497181353) false = box27688_1_gram5_left := by decide +kernel

private def box27688_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_1_gram5_run0 0 0 1 7 (-133334497181353) true).map Grid.toRows)
private def box27688_1_gram5_right : Option (Grid 12) := box27688_1_gram5_rightRows.map Grid.ofRows
private theorem box27688_1_gram5_right_eq : splitChild? row27688Orientation.signs box27688_1_gram5_run0 0 0 1 7 (-133334497181353) true = box27688_1_gram5_right := by decide +kernel

private def box27688_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_1_gram5_left.bind (run row27688Orientation.signs 19 0x21a3a253a352a152321052b652a3b573b27321303210b3979740213032102173327170313210))).map Grid.toRows)
private def box27688_1_gram6_run0 : Option (Grid 12) := box27688_1_gram6_run0Rows.map Grid.ofRows
private theorem box27688_1_gram6_run0_eq : (box27688_1_gram5_left.bind (run row27688Orientation.signs 19 0x21a3a253a352a152321052b652a3b573b27321303210b3979740213032102173327170313210)) = box27688_1_gram6_run0 := by decide +kernel

private theorem box27688_1_gram6_run : box27688_1_gram5_left.bind (run row27688Orientation.signs 19 0x21a3a253a352a152321052b652a3b573b27321303210b3979740213032102173327170313210) = box27688_1_gram6_run0 :=
  box27688_1_gram6_run0_eq

def box27688_1_gram6 : Tree 12 := .close 19 0x21a3a253a352a152321052b652a3b573b27321303210b3979740213032102173327170313210
private theorem box27688_1_gram6_checked : box27688_1_gram6.checkToFrom row27688Orientation.signs (fun _ => false) box27688_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box27688_1_gram6_run (by decide +kernel)

private def box27688_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_1_gram5_right.bind (run row27688Orientation.signs 6 0x9740403175a3437175417031))).map Grid.toRows)
private def box27688_1_gram7_run0 : Option (Grid 12) := box27688_1_gram7_run0Rows.map Grid.ofRows
private theorem box27688_1_gram7_run0_eq : (box27688_1_gram5_right.bind (run row27688Orientation.signs 6 0x9740403175a3437175417031)) = box27688_1_gram7_run0 := by decide +kernel

private theorem box27688_1_gram7_run : box27688_1_gram5_right.bind (run row27688Orientation.signs 6 0x9740403175a3437175417031) = box27688_1_gram7_run0 :=
  box27688_1_gram7_run0_eq

private def box27688_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_1_gram7_run0 0 0 3 7 (26738068584610) false).map Grid.toRows)
private def box27688_1_gram7_left : Option (Grid 12) := box27688_1_gram7_leftRows.map Grid.ofRows
private theorem box27688_1_gram7_left_eq : splitChild? row27688Orientation.signs box27688_1_gram7_run0 0 0 3 7 (26738068584610) false = box27688_1_gram7_left := by decide +kernel

private def box27688_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_1_gram7_run0 0 0 3 7 (26738068584610) true).map Grid.toRows)
private def box27688_1_gram7_right : Option (Grid 12) := box27688_1_gram7_rightRows.map Grid.ofRows
private theorem box27688_1_gram7_right_eq : splitChild? row27688Orientation.signs box27688_1_gram7_run0 0 0 3 7 (26738068584610) true = box27688_1_gram7_right := by decide +kernel

private def box27688_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_1_gram7_left.bind (run row27688Orientation.signs 14 0x7352753253b7b39752b675a3b573b27332709740b397a387b3757031))).map Grid.toRows)
private def box27688_1_gram8_run0 : Option (Grid 12) := box27688_1_gram8_run0Rows.map Grid.ofRows
private theorem box27688_1_gram8_run0_eq : (box27688_1_gram7_left.bind (run row27688Orientation.signs 14 0x7352753253b7b39752b675a3b573b27332709740b397a387b3757031)) = box27688_1_gram8_run0 := by decide +kernel

private theorem box27688_1_gram8_run : box27688_1_gram7_left.bind (run row27688Orientation.signs 14 0x7352753253b7b39752b675a3b573b27332709740b397a387b3757031) = box27688_1_gram8_run0 :=
  box27688_1_gram8_run0_eq

def box27688_1_gram8 : Tree 12 := .close 14 0x7352753253b7b39752b675a3b573b27332709740b397a387b3757031
private theorem box27688_1_gram8_checked : box27688_1_gram8.checkToFrom row27688Orientation.signs (fun _ => false) box27688_1_gram7_left = true :=
  Tree.checkToFrom_close_eq box27688_1_gram8_run (by decide +kernel)

private def box27688_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_1_gram7_right.bind (run row27688Orientation.signs 11 0x43b9b475b3754375b5a375a3b397a387b57354717531))).map Grid.toRows)
private def box27688_1_gram9_run0 : Option (Grid 12) := box27688_1_gram9_run0Rows.map Grid.ofRows
private theorem box27688_1_gram9_run0_eq : (box27688_1_gram7_right.bind (run row27688Orientation.signs 11 0x43b9b475b3754375b5a375a3b397a387b57354717531)) = box27688_1_gram9_run0 := by decide +kernel

private theorem box27688_1_gram9_run : box27688_1_gram7_right.bind (run row27688Orientation.signs 11 0x43b9b475b3754375b5a375a3b397a387b57354717531) = box27688_1_gram9_run0 :=
  box27688_1_gram9_run0_eq

def box27688_1_gram9 : Tree 12 := .close 11 0x43b9b475b3754375b5a375a3b397a387b57354717531
private theorem box27688_1_gram9_checked : box27688_1_gram9.checkToFrom row27688Orientation.signs (fun _ => false) box27688_1_gram7_right = true :=
  Tree.checkToFrom_close_eq box27688_1_gram9_run (by decide +kernel)

def box27688_1_gram7 : Tree 12 := .split 6 0x9740403175a3437175417031 3 7 (26738068584610) box27688_1_gram8 box27688_1_gram9
private theorem box27688_1_gram7_checked : box27688_1_gram7.checkToFrom row27688Orientation.signs (fun _ => false) box27688_1_gram5_right = true :=
  Tree.checkToFrom_split_eq box27688_1_gram7_run box27688_1_gram7_left_eq box27688_1_gram7_right_eq box27688_1_gram8_checked box27688_1_gram9_checked

def box27688_1_gram5 : Tree 12 := .split 1 0xa387 1 7 (-133334497181353) box27688_1_gram6 box27688_1_gram7
private theorem box27688_1_gram5_checked : box27688_1_gram5.checkToFrom row27688Orientation.signs (fun _ => false) box27688_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box27688_1_gram5_run box27688_1_gram5_left_eq box27688_1_gram5_right_eq box27688_1_gram6_checked box27688_1_gram7_checked

private def box27688_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_1_gram4_right.bind (run row27688Orientation.signs 3 0x75a3a3877531))).map Grid.toRows)
private def box27688_1_gram10_run0 : Option (Grid 12) := box27688_1_gram10_run0Rows.map Grid.ofRows
private theorem box27688_1_gram10_run0_eq : (box27688_1_gram4_right.bind (run row27688Orientation.signs 3 0x75a3a3877531)) = box27688_1_gram10_run0 := by decide +kernel

private theorem box27688_1_gram10_run : box27688_1_gram4_right.bind (run row27688Orientation.signs 3 0x75a3a3877531) = box27688_1_gram10_run0 :=
  box27688_1_gram10_run0_eq

def box27688_1_gram10 : Tree 12 := .close 3 0x75a3a3877531
private theorem box27688_1_gram10_checked : box27688_1_gram10.checkToFrom row27688Orientation.signs (fun _ => false) box27688_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box27688_1_gram10_run (by decide +kernel)

def box27688_1_gram4 : Tree 12 := .split 0 0x0 3 7 (38795402939581) box27688_1_gram5 box27688_1_gram10
private theorem box27688_1_gram4_checked : box27688_1_gram4.checkToFrom row27688Orientation.signs (fun _ => false) box27688_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box27688_1_gram4_run box27688_1_gram4_left_eq box27688_1_gram4_right_eq box27688_1_gram5_checked box27688_1_gram10_checked

def box27688_1_gram2 : Tree 12 := .split 0 0x0 1 7 (-157065249771695) box27688_1_gram3 box27688_1_gram4
private theorem box27688_1_gram2_checked : box27688_1_gram2.checkToFrom row27688Orientation.signs (fun _ => false) box27688_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box27688_1_gram2_run box27688_1_gram2_left_eq box27688_1_gram2_right_eq box27688_1_gram3_checked box27688_1_gram4_checked

private def box27688_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_1_gram1_right.bind (run row27688Orientation.signs 8 0x70317130732073107083807332717031))).map Grid.toRows)
private def box27688_1_gram11_run0 : Option (Grid 12) := box27688_1_gram11_run0Rows.map Grid.ofRows
private theorem box27688_1_gram11_run0_eq : (box27688_1_gram1_right.bind (run row27688Orientation.signs 8 0x70317130732073107083807332717031)) = box27688_1_gram11_run0 := by decide +kernel

private theorem box27688_1_gram11_run : box27688_1_gram1_right.bind (run row27688Orientation.signs 8 0x70317130732073107083807332717031) = box27688_1_gram11_run0 :=
  box27688_1_gram11_run0_eq

def box27688_1_gram11 : Tree 12 := .close 8 0x70317130732073107083807332717031
private theorem box27688_1_gram11_checked : box27688_1_gram11.checkToFrom row27688Orientation.signs (fun _ => false) box27688_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box27688_1_gram11_run (by decide +kernel)

def box27688_1_gram1 : Tree 12 := .split 1 0x7341 3 7 (62910071649523) box27688_1_gram2 box27688_1_gram11
private theorem box27688_1_gram1_checked : box27688_1_gram1.checkToFrom row27688Orientation.signs (fun _ => false) box27688_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27688_1_gram1_run box27688_1_gram1_left_eq box27688_1_gram1_right_eq box27688_1_gram2_checked box27688_1_gram11_checked

private def box27688_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_1_gram0_right.bind (run row27688Orientation.signs 2 0xa1877541))).map Grid.toRows)
private def box27688_1_gram12_run0 : Option (Grid 12) := box27688_1_gram12_run0Rows.map Grid.ofRows
private theorem box27688_1_gram12_run0_eq : (box27688_1_gram0_right.bind (run row27688Orientation.signs 2 0xa1877541)) = box27688_1_gram12_run0 := by decide +kernel

private theorem box27688_1_gram12_run : box27688_1_gram0_right.bind (run row27688Orientation.signs 2 0xa1877541) = box27688_1_gram12_run0 :=
  box27688_1_gram12_run0_eq

private def box27688_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_1_gram12_run0 0 0 3 7 (93639293047800) false).map Grid.toRows)
private def box27688_1_gram12_left : Option (Grid 12) := box27688_1_gram12_leftRows.map Grid.ofRows
private theorem box27688_1_gram12_left_eq : splitChild? row27688Orientation.signs box27688_1_gram12_run0 0 0 3 7 (93639293047800) false = box27688_1_gram12_left := by decide +kernel

private def box27688_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_1_gram12_run0 0 0 3 7 (93639293047800) true).map Grid.toRows)
private def box27688_1_gram12_right : Option (Grid 12) := box27688_1_gram12_rightRows.map Grid.ofRows
private theorem box27688_1_gram12_right_eq : splitChild? row27688Orientation.signs box27688_1_gram12_run0 0 0 3 7 (93639293047800) true = box27688_1_gram12_right := by decide +kernel

private theorem box27688_1_gram13_run : box27688_1_gram12_left.bind (run row27688Orientation.signs 0 0x0) = box27688_1_gram12_left :=
  run_from_zero row27688Orientation.signs 0 box27688_1_gram12_left

private def box27688_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_1_gram12_left 0 0 1 7 (-62142239410325) false).map Grid.toRows)
private def box27688_1_gram13_left : Option (Grid 12) := box27688_1_gram13_leftRows.map Grid.ofRows
private theorem box27688_1_gram13_left_eq : splitChild? row27688Orientation.signs box27688_1_gram12_left 0 0 1 7 (-62142239410325) false = box27688_1_gram13_left := by decide +kernel

private def box27688_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_1_gram12_left 0 0 1 7 (-62142239410325) true).map Grid.toRows)
private def box27688_1_gram13_right : Option (Grid 12) := box27688_1_gram13_rightRows.map Grid.ofRows
private theorem box27688_1_gram13_right_eq : splitChild? row27688Orientation.signs box27688_1_gram12_left 0 0 1 7 (-62142239410325) true = box27688_1_gram13_right := by decide +kernel

private theorem box27688_1_gram14_run : box27688_1_gram13_left.bind (run row27688Orientation.signs 0 0x0) = box27688_1_gram13_left :=
  run_from_zero row27688Orientation.signs 0 box27688_1_gram13_left

private def box27688_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_1_gram13_left 0 0 3 7 (54160013638720) false).map Grid.toRows)
private def box27688_1_gram14_left : Option (Grid 12) := box27688_1_gram14_leftRows.map Grid.ofRows
private theorem box27688_1_gram14_left_eq : splitChild? row27688Orientation.signs box27688_1_gram13_left 0 0 3 7 (54160013638720) false = box27688_1_gram14_left := by decide +kernel

private def box27688_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_1_gram13_left 0 0 3 7 (54160013638720) true).map Grid.toRows)
private def box27688_1_gram14_right : Option (Grid 12) := box27688_1_gram14_rightRows.map Grid.ofRows
private theorem box27688_1_gram14_right_eq : splitChild? row27688Orientation.signs box27688_1_gram13_left 0 0 3 7 (54160013638720) true = box27688_1_gram14_right := by decide +kernel

private theorem box27688_1_gram15_run : box27688_1_gram14_left.bind (run row27688Orientation.signs 0 0x0) = box27688_1_gram14_left :=
  run_from_zero row27688Orientation.signs 0 box27688_1_gram14_left

private def box27688_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_1_gram14_left 0 0 1 7 (-85872992000668) false).map Grid.toRows)
private def box27688_1_gram15_left : Option (Grid 12) := box27688_1_gram15_leftRows.map Grid.ofRows
private theorem box27688_1_gram15_left_eq : splitChild? row27688Orientation.signs box27688_1_gram14_left 0 0 1 7 (-85872992000668) false = box27688_1_gram15_left := by decide +kernel

private def box27688_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_1_gram14_left 0 0 1 7 (-85872992000668) true).map Grid.toRows)
private def box27688_1_gram15_right : Option (Grid 12) := box27688_1_gram15_rightRows.map Grid.ofRows
private theorem box27688_1_gram15_right_eq : splitChild? row27688Orientation.signs box27688_1_gram14_left 0 0 1 7 (-85872992000668) true = box27688_1_gram15_right := by decide +kernel

private theorem box27688_1_gram16_run : box27688_1_gram15_left.bind (run row27688Orientation.signs 0 0x0) = box27688_1_gram15_left :=
  run_from_zero row27688Orientation.signs 0 box27688_1_gram15_left

private def box27688_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_1_gram15_left 0 0 3 7 (34420373934180) false).map Grid.toRows)
private def box27688_1_gram16_left : Option (Grid 12) := box27688_1_gram16_leftRows.map Grid.ofRows
private theorem box27688_1_gram16_left_eq : splitChild? row27688Orientation.signs box27688_1_gram15_left 0 0 3 7 (34420373934180) false = box27688_1_gram16_left := by decide +kernel

private def box27688_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_1_gram15_left 0 0 3 7 (34420373934180) true).map Grid.toRows)
private def box27688_1_gram16_right : Option (Grid 12) := box27688_1_gram16_rightRows.map Grid.ofRows
private theorem box27688_1_gram16_right_eq : splitChild? row27688Orientation.signs box27688_1_gram15_left 0 0 3 7 (34420373934180) true = box27688_1_gram16_right := by decide +kernel

private def box27688_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_1_gram16_left.bind (run row27688Orientation.signs 2 0x75a3a387))).map Grid.toRows)
private def box27688_1_gram17_run0 : Option (Grid 12) := box27688_1_gram17_run0Rows.map Grid.ofRows
private theorem box27688_1_gram17_run0_eq : (box27688_1_gram16_left.bind (run row27688Orientation.signs 2 0x75a3a387)) = box27688_1_gram17_run0 := by decide +kernel

private theorem box27688_1_gram17_run : box27688_1_gram16_left.bind (run row27688Orientation.signs 2 0x75a3a387) = box27688_1_gram17_run0 :=
  box27688_1_gram17_run0_eq

private def box27688_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_1_gram17_run0 0 0 1 7 (-97738368295839) false).map Grid.toRows)
private def box27688_1_gram17_left : Option (Grid 12) := box27688_1_gram17_leftRows.map Grid.ofRows
private theorem box27688_1_gram17_left_eq : splitChild? row27688Orientation.signs box27688_1_gram17_run0 0 0 1 7 (-97738368295839) false = box27688_1_gram17_left := by decide +kernel

private def box27688_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_1_gram17_run0 0 0 1 7 (-97738368295839) true).map Grid.toRows)
private def box27688_1_gram17_right : Option (Grid 12) := box27688_1_gram17_rightRows.map Grid.ofRows
private theorem box27688_1_gram17_right_eq : splitChild? row27688Orientation.signs box27688_1_gram17_run0 0 0 1 7 (-97738368295839) true = box27688_1_gram17_right := by decide +kernel

private def box27688_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_1_gram17_left.bind (run row27688Orientation.signs 10 0x52b6b573b273b397974052734031327043717031))).map Grid.toRows)
private def box27688_1_gram18_run0 : Option (Grid 12) := box27688_1_gram18_run0Rows.map Grid.ofRows
private theorem box27688_1_gram18_run0_eq : (box27688_1_gram17_left.bind (run row27688Orientation.signs 10 0x52b6b573b273b397974052734031327043717031)) = box27688_1_gram18_run0 := by decide +kernel

private theorem box27688_1_gram18_run : box27688_1_gram17_left.bind (run row27688Orientation.signs 10 0x52b6b573b273b397974052734031327043717031) = box27688_1_gram18_run0 :=
  box27688_1_gram18_run0_eq

def box27688_1_gram18 : Tree 12 := .close 10 0x52b6b573b273b397974052734031327043717031
private theorem box27688_1_gram18_checked : box27688_1_gram18.checkToFrom row27688Orientation.signs (fun _ => false) box27688_1_gram17_left = true :=
  Tree.checkToFrom_close_eq box27688_1_gram18_run (by decide +kernel)

private def box27688_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_1_gram17_right.bind (run row27688Orientation.signs 16 0x43b9b375b4715371b175b173753252b6b175b573b2733270b375758143717031))).map Grid.toRows)
private def box27688_1_gram19_run0 : Option (Grid 12) := box27688_1_gram19_run0Rows.map Grid.ofRows
private theorem box27688_1_gram19_run0_eq : (box27688_1_gram17_right.bind (run row27688Orientation.signs 16 0x43b9b375b4715371b175b173753252b6b175b573b2733270b375758143717031)) = box27688_1_gram19_run0 := by decide +kernel

private theorem box27688_1_gram19_run : box27688_1_gram17_right.bind (run row27688Orientation.signs 16 0x43b9b375b4715371b175b173753252b6b175b573b2733270b375758143717031) = box27688_1_gram19_run0 :=
  box27688_1_gram19_run0_eq

def box27688_1_gram19 : Tree 12 := .close 16 0x43b9b375b4715371b175b173753252b6b175b573b2733270b375758143717031
private theorem box27688_1_gram19_checked : box27688_1_gram19.checkToFrom row27688Orientation.signs (fun _ => false) box27688_1_gram17_right = true :=
  Tree.checkToFrom_close_eq box27688_1_gram19_run (by decide +kernel)

def box27688_1_gram17 : Tree 12 := .split 2 0x75a3a387 1 7 (-97738368295839) box27688_1_gram18 box27688_1_gram19
private theorem box27688_1_gram17_checked : box27688_1_gram17.checkToFrom row27688Orientation.signs (fun _ => false) box27688_1_gram16_left = true :=
  Tree.checkToFrom_split_eq box27688_1_gram17_run box27688_1_gram17_left_eq box27688_1_gram17_right_eq box27688_1_gram18_checked box27688_1_gram19_checked

private def box27688_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_1_gram16_right.bind (run row27688Orientation.signs 13 0x43b9b475b375437575a3b57354715371b3a9b37575a3a973a387))).map Grid.toRows)
private def box27688_1_gram20_run0 : Option (Grid 12) := box27688_1_gram20_run0Rows.map Grid.ofRows
private theorem box27688_1_gram20_run0_eq : (box27688_1_gram16_right.bind (run row27688Orientation.signs 13 0x43b9b475b375437575a3b57354715371b3a9b37575a3a973a387)) = box27688_1_gram20_run0 := by decide +kernel

private theorem box27688_1_gram20_run : box27688_1_gram16_right.bind (run row27688Orientation.signs 13 0x43b9b475b375437575a3b57354715371b3a9b37575a3a973a387) = box27688_1_gram20_run0 :=
  box27688_1_gram20_run0_eq

def box27688_1_gram20 : Tree 12 := .close 13 0x43b9b475b375437575a3b57354715371b3a9b37575a3a973a387
private theorem box27688_1_gram20_checked : box27688_1_gram20.checkToFrom row27688Orientation.signs (fun _ => false) box27688_1_gram16_right = true :=
  Tree.checkToFrom_close_eq box27688_1_gram20_run (by decide +kernel)

def box27688_1_gram16 : Tree 12 := .split 0 0x0 3 7 (34420373934180) box27688_1_gram17 box27688_1_gram20
private theorem box27688_1_gram16_checked : box27688_1_gram16.checkToFrom row27688Orientation.signs (fun _ => false) box27688_1_gram15_left = true :=
  Tree.checkToFrom_split_eq box27688_1_gram16_run box27688_1_gram16_left_eq box27688_1_gram16_right_eq box27688_1_gram17_checked box27688_1_gram20_checked

private def box27688_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_1_gram15_right.bind (run row27688Orientation.signs 15 0xa940403143b9a087b375a471a0517051a187b57380737581437175417031))).map Grid.toRows)
private def box27688_1_gram21_run0 : Option (Grid 12) := box27688_1_gram21_run0Rows.map Grid.ofRows
private theorem box27688_1_gram21_run0_eq : (box27688_1_gram15_right.bind (run row27688Orientation.signs 15 0xa940403143b9a087b375a471a0517051a187b57380737581437175417031)) = box27688_1_gram21_run0 := by decide +kernel

private theorem box27688_1_gram21_run : box27688_1_gram15_right.bind (run row27688Orientation.signs 15 0xa940403143b9a087b375a471a0517051a187b57380737581437175417031) = box27688_1_gram21_run0 :=
  box27688_1_gram21_run0_eq

private def box27688_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_1_gram21_run0 0 0 3 7 (34420373934180) false).map Grid.toRows)
private def box27688_1_gram21_left : Option (Grid 12) := box27688_1_gram21_leftRows.map Grid.ofRows
private theorem box27688_1_gram21_left_eq : splitChild? row27688Orientation.signs box27688_1_gram21_run0 0 0 3 7 (34420373934180) false = box27688_1_gram21_left := by decide +kernel

private def box27688_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_1_gram21_run0 0 0 3 7 (34420373934180) true).map Grid.toRows)
private def box27688_1_gram21_right : Option (Grid 12) := box27688_1_gram21_rightRows.map Grid.ofRows
private theorem box27688_1_gram21_right_eq : splitChild? row27688Orientation.signs box27688_1_gram21_run0 0 0 3 7 (34420373934180) true = box27688_1_gram21_right := by decide +kernel

private def box27688_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_1_gram21_left.bind (run row27688Orientation.signs 32 0x43212130321043b942b732b721b7b1a521a5b375a175b265b394b1747532b571b49043b952b6b375b175b273b073b571b394b174b490b073b072b175b265b5735273b17321734031327043b9b0a7a08752b6b375b5738073537143717031))).map Grid.toRows)
private def box27688_1_gram22_run0 : Option (Grid 12) := box27688_1_gram22_run0Rows.map Grid.ofRows
private theorem box27688_1_gram22_run0_eq : (box27688_1_gram21_left.bind (run row27688Orientation.signs 32 0x43212130321043b942b732b721b7b1a521a5b375a175b265b394b1747532b571b49043b952b6b375b175b273b073b571b394b174b490b073b072b175b265b5735273b17321734031327043b9b0a7a08752b6b375b5738073537143717031)) = box27688_1_gram22_run0 := by decide +kernel

private def box27688_1_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_1_gram22_run0.bind (run row27688Orientation.signs 15 0x43212130321043b942b732b721b7b1a521a5b375a175b265b394b1747532))).map Grid.toRows)
private def box27688_1_gram22_run32 : Option (Grid 12) := box27688_1_gram22_run32Rows.map Grid.ofRows
private theorem box27688_1_gram22_run32_eq : (box27688_1_gram22_run0.bind (run row27688Orientation.signs 15 0x43212130321043b942b732b721b7b1a521a5b375a175b265b394b1747532)) = box27688_1_gram22_run32 := by decide +kernel

private theorem box27688_1_gram22_run : box27688_1_gram21_left.bind (run row27688Orientation.signs 47 0x43212130321043b942b732b721b7b1a521a5b375a175b265b394b1747532b571b49043b952b6b375b175b273b073b571b394b174b490b073b072b175b265b5735273b17321734031327043b9b0a7a08752b6b375b5738073537143717031) = box27688_1_gram22_run32 :=
  run_from_eq row27688Orientation.signs 32 15 0x43212130321043b942b732b721b7b1a521a5b375a175b265b394b1747532b571b49043b952b6b375b175b273b073b571b394b174b490b073b072b175b265b5735273b17321734031327043b9b0a7a08752b6b375b5738073537143717031 box27688_1_gram22_run0_eq (box27688_1_gram22_run32_eq)

def box27688_1_gram22 : Tree 12 := .close 47 0x43212130321043b942b732b721b7b1a521a5b375a175b265b394b1747532b571b49043b952b6b375b175b273b073b571b394b174b490b073b072b175b265b5735273b17321734031327043b9b0a7a08752b6b375b5738073537143717031
private theorem box27688_1_gram22_checked : box27688_1_gram22.checkToFrom row27688Orientation.signs (fun _ => false) box27688_1_gram21_left = true :=
  Tree.checkToFrom_close_eq box27688_1_gram22_run (by decide +kernel)

private def box27688_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_1_gram21_right.bind (run row27688Orientation.signs 20 0x2175758371532153537273527532213052b675a352a3b573b273a2733270b3a9a387b37575837031))).map Grid.toRows)
private def box27688_1_gram23_run0 : Option (Grid 12) := box27688_1_gram23_run0Rows.map Grid.ofRows
private theorem box27688_1_gram23_run0_eq : (box27688_1_gram21_right.bind (run row27688Orientation.signs 20 0x2175758371532153537273527532213052b675a352a3b573b273a2733270b3a9a387b37575837031)) = box27688_1_gram23_run0 := by decide +kernel

private theorem box27688_1_gram23_run : box27688_1_gram21_right.bind (run row27688Orientation.signs 20 0x2175758371532153537273527532213052b675a352a3b573b273a2733270b3a9a387b37575837031) = box27688_1_gram23_run0 :=
  box27688_1_gram23_run0_eq

def box27688_1_gram23 : Tree 12 := .close 20 0x2175758371532153537273527532213052b675a352a3b573b273a2733270b3a9a387b37575837031
private theorem box27688_1_gram23_checked : box27688_1_gram23.checkToFrom row27688Orientation.signs (fun _ => false) box27688_1_gram21_right = true :=
  Tree.checkToFrom_close_eq box27688_1_gram23_run (by decide +kernel)

def box27688_1_gram21 : Tree 12 := .split 15 0xa940403143b9a087b375a471a0517051a187b57380737581437175417031 3 7 (34420373934180) box27688_1_gram22 box27688_1_gram23
private theorem box27688_1_gram21_checked : box27688_1_gram21.checkToFrom row27688Orientation.signs (fun _ => false) box27688_1_gram15_right = true :=
  Tree.checkToFrom_split_eq box27688_1_gram21_run box27688_1_gram21_left_eq box27688_1_gram21_right_eq box27688_1_gram22_checked box27688_1_gram23_checked

def box27688_1_gram15 : Tree 12 := .split 0 0x0 1 7 (-85872992000668) box27688_1_gram16 box27688_1_gram21
private theorem box27688_1_gram15_checked : box27688_1_gram15.checkToFrom row27688Orientation.signs (fun _ => false) box27688_1_gram14_left = true :=
  Tree.checkToFrom_split_eq box27688_1_gram15_run box27688_1_gram15_left_eq box27688_1_gram15_right_eq box27688_1_gram16_checked box27688_1_gram21_checked

private def box27688_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_1_gram14_right.bind (run row27688Orientation.signs 4 0x7583538775a3a387))).map Grid.toRows)
private def box27688_1_gram24_run0 : Option (Grid 12) := box27688_1_gram24_run0Rows.map Grid.ofRows
private theorem box27688_1_gram24_run0_eq : (box27688_1_gram14_right.bind (run row27688Orientation.signs 4 0x7583538775a3a387)) = box27688_1_gram24_run0 := by decide +kernel

private theorem box27688_1_gram24_run : box27688_1_gram14_right.bind (run row27688Orientation.signs 4 0x7583538775a3a387) = box27688_1_gram24_run0 :=
  box27688_1_gram24_run0_eq

def box27688_1_gram24 : Tree 12 := .close 4 0x7583538775a3a387
private theorem box27688_1_gram24_checked : box27688_1_gram24.checkToFrom row27688Orientation.signs (fun _ => false) box27688_1_gram14_right = true :=
  Tree.checkToFrom_close_eq box27688_1_gram24_run (by decide +kernel)

def box27688_1_gram14 : Tree 12 := .split 0 0x0 3 7 (54160013638720) box27688_1_gram15 box27688_1_gram24
private theorem box27688_1_gram14_checked : box27688_1_gram14.checkToFrom row27688Orientation.signs (fun _ => false) box27688_1_gram13_left = true :=
  Tree.checkToFrom_split_eq box27688_1_gram14_run box27688_1_gram14_left_eq box27688_1_gram14_right_eq box27688_1_gram15_checked box27688_1_gram24_checked

private def box27688_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_1_gram13_right.bind (run row27688Orientation.signs 32 0x7532321032b721b7b1a7a18752b673857185b375b175b2655273537132702130b5a852b6b8a5738585715371705170313270b5a773857185b875b5737581857175417031))).map Grid.toRows)
private def box27688_1_gram25_run0 : Option (Grid 12) := box27688_1_gram25_run0Rows.map Grid.ofRows
private theorem box27688_1_gram25_run0_eq : (box27688_1_gram13_right.bind (run row27688Orientation.signs 32 0x7532321032b721b7b1a7a18752b673857185b375b175b2655273537132702130b5a852b6b8a5738585715371705170313270b5a773857185b875b5737581857175417031)) = box27688_1_gram25_run0 := by decide +kernel

private def box27688_1_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_1_gram25_run0.bind (run row27688Orientation.signs 2 0x75323210))).map Grid.toRows)
private def box27688_1_gram25_run32 : Option (Grid 12) := box27688_1_gram25_run32Rows.map Grid.ofRows
private theorem box27688_1_gram25_run32_eq : (box27688_1_gram25_run0.bind (run row27688Orientation.signs 2 0x75323210)) = box27688_1_gram25_run32 := by decide +kernel

private theorem box27688_1_gram25_run : box27688_1_gram13_right.bind (run row27688Orientation.signs 34 0x7532321032b721b7b1a7a18752b673857185b375b175b2655273537132702130b5a852b6b8a5738585715371705170313270b5a773857185b875b5737581857175417031) = box27688_1_gram25_run32 :=
  run_from_eq row27688Orientation.signs 32 2 0x7532321032b721b7b1a7a18752b673857185b375b175b2655273537132702130b5a852b6b8a5738585715371705170313270b5a773857185b875b5737581857175417031 box27688_1_gram25_run0_eq (box27688_1_gram25_run32_eq)

def box27688_1_gram25 : Tree 12 := .close 34 0x7532321032b721b7b1a7a18752b673857185b375b175b2655273537132702130b5a852b6b8a5738585715371705170313270b5a773857185b875b5737581857175417031
private theorem box27688_1_gram25_checked : box27688_1_gram25.checkToFrom row27688Orientation.signs (fun _ => false) box27688_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box27688_1_gram25_run (by decide +kernel)

def box27688_1_gram13 : Tree 12 := .split 0 0x0 1 7 (-62142239410325) box27688_1_gram14 box27688_1_gram25
private theorem box27688_1_gram13_checked : box27688_1_gram13.checkToFrom row27688Orientation.signs (fun _ => false) box27688_1_gram12_left = true :=
  Tree.checkToFrom_split_eq box27688_1_gram13_run box27688_1_gram13_left_eq box27688_1_gram13_right_eq box27688_1_gram14_checked box27688_1_gram25_checked

private def box27688_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_1_gram12_right.bind (run row27688Orientation.signs 9 0x31a7a397a387a18771a57385a17571547583))).map Grid.toRows)
private def box27688_1_gram26_run0 : Option (Grid 12) := box27688_1_gram26_run0Rows.map Grid.ofRows
private theorem box27688_1_gram26_run0_eq : (box27688_1_gram12_right.bind (run row27688Orientation.signs 9 0x31a7a397a387a18771a57385a17571547583)) = box27688_1_gram26_run0 := by decide +kernel

private theorem box27688_1_gram26_run : box27688_1_gram12_right.bind (run row27688Orientation.signs 9 0x31a7a397a387a18771a57385a17571547583) = box27688_1_gram26_run0 :=
  box27688_1_gram26_run0_eq

def box27688_1_gram26 : Tree 12 := .close 9 0x31a7a397a387a18771a57385a17571547583
private theorem box27688_1_gram26_checked : box27688_1_gram26.checkToFrom row27688Orientation.signs (fun _ => false) box27688_1_gram12_right = true :=
  Tree.checkToFrom_close_eq box27688_1_gram26_run (by decide +kernel)

def box27688_1_gram12 : Tree 12 := .split 2 0xa1877541 3 7 (93639293047800) box27688_1_gram13 box27688_1_gram26
private theorem box27688_1_gram12_checked : box27688_1_gram12.checkToFrom row27688Orientation.signs (fun _ => false) box27688_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27688_1_gram12_run box27688_1_gram12_left_eq box27688_1_gram12_right_eq box27688_1_gram13_checked box27688_1_gram26_checked

def box27688_1_gram0 : Tree 12 := .split 8 0x8051508373a8b276438597b480545481 1 7 (-109603744591010) box27688_1_gram1 box27688_1_gram12
private theorem box27688_1_gram0_checked : box27688_1_gram0.checkToFrom row27688Orientation.signs (fun _ => false) box27688_1_start = true :=
  Tree.checkToFrom_split_eq box27688_1_gram0_run box27688_1_gram0_left_eq box27688_1_gram0_right_eq box27688_1_gram1_checked box27688_1_gram12_checked

def box27688_1 : CoherenceTree 12 := .box box27688_1_gram0

theorem box27688_1_checked : box27688_1.withAngles row27688Pattern row27688Orientation.signs row27688Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27688Pattern) (s := row27688Orientation.signs) (cuts := row27688Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27688_1_gram0)
    box27688_1_start_eq box27688_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
