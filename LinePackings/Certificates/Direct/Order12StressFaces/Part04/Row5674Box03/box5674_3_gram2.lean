module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box03.Bounds

/-! # Gram checks for row 5674 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5674_3_gram2_run : box5674_3_gram1_left.bind (run row5674Orientation.signs 0 0x0) = box5674_3_gram1_left :=
  run_from_zero row5674Orientation.signs 0 box5674_3_gram1_left

private def box5674_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram1_left 0 0 3 9 (-129712868400371) false).map Grid.toRows)
private def box5674_3_gram2_left : Option (Grid 12) := box5674_3_gram2_leftRows.map Grid.ofRows
private theorem box5674_3_gram2_left_eq : splitChild? row5674Orientation.signs box5674_3_gram1_left 0 0 3 9 (-129712868400371) false = box5674_3_gram2_left := by decide +kernel

private def box5674_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram1_left 0 0 3 9 (-129712868400371) true).map Grid.toRows)
private def box5674_3_gram2_right : Option (Grid 12) := box5674_3_gram2_rightRows.map Grid.ofRows
private theorem box5674_3_gram2_right_eq : splitChild? row5674Orientation.signs box5674_3_gram1_left 0 0 3 9 (-129712868400371) true = box5674_3_gram2_right := by decide +kernel

private theorem box5674_3_gram3_run : box5674_3_gram2_left.bind (run row5674Orientation.signs 0 0x0) = box5674_3_gram2_left :=
  run_from_zero row5674Orientation.signs 0 box5674_3_gram2_left

private def box5674_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram2_left 0 0 7 9 (-158156286363845) false).map Grid.toRows)
private def box5674_3_gram3_left : Option (Grid 12) := box5674_3_gram3_leftRows.map Grid.ofRows
private theorem box5674_3_gram3_left_eq : splitChild? row5674Orientation.signs box5674_3_gram2_left 0 0 7 9 (-158156286363845) false = box5674_3_gram3_left := by decide +kernel

private def box5674_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram2_left 0 0 7 9 (-158156286363845) true).map Grid.toRows)
private def box5674_3_gram3_right : Option (Grid 12) := box5674_3_gram3_rightRows.map Grid.ofRows
private theorem box5674_3_gram3_right_eq : splitChild? row5674Orientation.signs box5674_3_gram2_left 0 0 7 9 (-158156286363845) true = box5674_3_gram3_right := by decide +kernel

private def box5674_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram3_left.bind (run row5674Orientation.signs 2 0x98a7a397))).map Grid.toRows)
private def box5674_3_gram4_run0 : Option (Grid 12) := box5674_3_gram4_run0Rows.map Grid.ofRows
private theorem box5674_3_gram4_run0_eq : (box5674_3_gram3_left.bind (run row5674Orientation.signs 2 0x98a7a397)) = box5674_3_gram4_run0 := by decide +kernel

private theorem box5674_3_gram4_run : box5674_3_gram3_left.bind (run row5674Orientation.signs 2 0x98a7a397) = box5674_3_gram4_run0 :=
  box5674_3_gram4_run0_eq

private def box5674_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram4_run0 0 0 1 9 (61054112588889) false).map Grid.toRows)
private def box5674_3_gram4_left : Option (Grid 12) := box5674_3_gram4_leftRows.map Grid.ofRows
private theorem box5674_3_gram4_left_eq : splitChild? row5674Orientation.signs box5674_3_gram4_run0 0 0 1 9 (61054112588889) false = box5674_3_gram4_left := by decide +kernel

private def box5674_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram4_run0 0 0 1 9 (61054112588889) true).map Grid.toRows)
private def box5674_3_gram4_right : Option (Grid 12) := box5674_3_gram4_rightRows.map Grid.ofRows
private theorem box5674_3_gram4_right_eq : splitChild? row5674Orientation.signs box5674_3_gram4_run0 0 0 1 9 (61054112588889) true = box5674_3_gram4_right := by decide +kernel

private theorem box5674_3_gram5_run : box5674_3_gram4_left.bind (run row5674Orientation.signs 0 0x0) = box5674_3_gram4_left :=
  run_from_zero row5674Orientation.signs 0 box5674_3_gram4_left

private def box5674_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram4_left 0 0 3 9 (-167489247583308) false).map Grid.toRows)
private def box5674_3_gram5_left : Option (Grid 12) := box5674_3_gram5_leftRows.map Grid.ofRows
private theorem box5674_3_gram5_left_eq : splitChild? row5674Orientation.signs box5674_3_gram4_left 0 0 3 9 (-167489247583308) false = box5674_3_gram5_left := by decide +kernel

private def box5674_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram4_left 0 0 3 9 (-167489247583308) true).map Grid.toRows)
private def box5674_3_gram5_right : Option (Grid 12) := box5674_3_gram5_rightRows.map Grid.ofRows
private theorem box5674_3_gram5_right_eq : splitChild? row5674Orientation.signs box5674_3_gram4_left 0 0 3 9 (-167489247583308) true = box5674_3_gram5_right := by decide +kernel

private def box5674_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram5_left.bind (run row5674Orientation.signs 1 0x9063))).map Grid.toRows)
private def box5674_3_gram6_run0 : Option (Grid 12) := box5674_3_gram6_run0Rows.map Grid.ofRows
private theorem box5674_3_gram6_run0_eq : (box5674_3_gram5_left.bind (run row5674Orientation.signs 1 0x9063)) = box5674_3_gram6_run0 := by decide +kernel

private theorem box5674_3_gram6_run : box5674_3_gram5_left.bind (run row5674Orientation.signs 1 0x9063) = box5674_3_gram6_run0 :=
  box5674_3_gram6_run0_eq

private def box5674_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram6_run0 0 0 7 9 (-181710956565045) false).map Grid.toRows)
private def box5674_3_gram6_left : Option (Grid 12) := box5674_3_gram6_leftRows.map Grid.ofRows
private theorem box5674_3_gram6_left_eq : splitChild? row5674Orientation.signs box5674_3_gram6_run0 0 0 7 9 (-181710956565045) false = box5674_3_gram6_left := by decide +kernel

private def box5674_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram6_run0 0 0 7 9 (-181710956565045) true).map Grid.toRows)
private def box5674_3_gram6_right : Option (Grid 12) := box5674_3_gram6_rightRows.map Grid.ofRows
private theorem box5674_3_gram6_right_eq : splitChild? row5674Orientation.signs box5674_3_gram6_run0 0 0 7 9 (-181710956565045) true = box5674_3_gram6_right := by decide +kernel

private def box5674_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram6_left.bind (run row5674Orientation.signs 1 0x9074))).map Grid.toRows)
private def box5674_3_gram7_run0 : Option (Grid 12) := box5674_3_gram7_run0Rows.map Grid.ofRows
private theorem box5674_3_gram7_run0_eq : (box5674_3_gram6_left.bind (run row5674Orientation.signs 1 0x9074)) = box5674_3_gram7_run0 := by decide +kernel

private theorem box5674_3_gram7_run : box5674_3_gram6_left.bind (run row5674Orientation.signs 1 0x9074) = box5674_3_gram7_run0 :=
  box5674_3_gram7_run0_eq

def box5674_3_gram7 : Tree 12 := .close 1 0x9074
private theorem box5674_3_gram7_checked : box5674_3_gram7.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box5674_3_gram7_run (by decide +kernel)

private def box5674_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram6_right.bind (run row5674Orientation.signs 5 0xa1b3a193a063a697a397))).map Grid.toRows)
private def box5674_3_gram8_run0 : Option (Grid 12) := box5674_3_gram8_run0Rows.map Grid.ofRows
private theorem box5674_3_gram8_run0_eq : (box5674_3_gram6_right.bind (run row5674Orientation.signs 5 0xa1b3a193a063a697a397)) = box5674_3_gram8_run0 := by decide +kernel

private theorem box5674_3_gram8_run : box5674_3_gram6_right.bind (run row5674Orientation.signs 5 0xa1b3a193a063a697a397) = box5674_3_gram8_run0 :=
  box5674_3_gram8_run0_eq

private def box5674_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram8_run0 0 0 1 9 (38941188872765) false).map Grid.toRows)
private def box5674_3_gram8_left : Option (Grid 12) := box5674_3_gram8_leftRows.map Grid.ofRows
private theorem box5674_3_gram8_left_eq : splitChild? row5674Orientation.signs box5674_3_gram8_run0 0 0 1 9 (38941188872765) false = box5674_3_gram8_left := by decide +kernel

private def box5674_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram8_run0 0 0 1 9 (38941188872765) true).map Grid.toRows)
private def box5674_3_gram8_right : Option (Grid 12) := box5674_3_gram8_rightRows.map Grid.ofRows
private theorem box5674_3_gram8_right_eq : splitChild? row5674Orientation.signs box5674_3_gram8_run0 0 0 1 9 (38941188872765) true = box5674_3_gram8_right := by decide +kernel

private def box5674_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram8_left.bind (run row5674Orientation.signs 8 0x937297327290927072a990a7a097a29595a2a092a29192619031))).map Grid.toRows)
private def box5674_3_gram9_run0 : Option (Grid 12) := box5674_3_gram9_run0Rows.map Grid.ofRows
private theorem box5674_3_gram9_run0_eq : (box5674_3_gram8_left.bind (run row5674Orientation.signs 8 0x937297327290927072a990a7a097a29595a2a092a29192619031)) = box5674_3_gram9_run0 := by decide +kernel

private def box5674_3_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram9_run0.bind (run row5674Orientation.signs 5 0x937297327290927072a9))).map Grid.toRows)
private def box5674_3_gram9_run8 : Option (Grid 12) := box5674_3_gram9_run8Rows.map Grid.ofRows
private theorem box5674_3_gram9_run8_eq : (box5674_3_gram9_run0.bind (run row5674Orientation.signs 5 0x937297327290927072a9)) = box5674_3_gram9_run8 := by decide +kernel

private theorem box5674_3_gram9_run : box5674_3_gram8_left.bind (run row5674Orientation.signs 13 0x937297327290927072a990a7a097a29595a2a092a29192619031) = box5674_3_gram9_run8 :=
  run_from_eq row5674Orientation.signs 8 5 0x937297327290927072a990a7a097a29595a2a092a29192619031 box5674_3_gram9_run0_eq (box5674_3_gram9_run8_eq)

def box5674_3_gram9 : Tree 12 := .close 13 0x937297327290927072a990a7a097a29595a2a092a29192619031
private theorem box5674_3_gram9_checked : box5674_3_gram9.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box5674_3_gram9_run (by decide +kernel)

private def box5674_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram8_right.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_3_gram10_run0 : Option (Grid 12) := box5674_3_gram10_run0Rows.map Grid.ofRows
private theorem box5674_3_gram10_run0_eq : (box5674_3_gram8_right.bind (run row5674Orientation.signs 1 0x9031)) = box5674_3_gram10_run0 := by decide +kernel

private theorem box5674_3_gram10_run : box5674_3_gram8_right.bind (run row5674Orientation.signs 1 0x9031) = box5674_3_gram10_run0 :=
  box5674_3_gram10_run0_eq

def box5674_3_gram10 : Tree 12 := .close 1 0x9031
private theorem box5674_3_gram10_checked : box5674_3_gram10.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box5674_3_gram10_run (by decide +kernel)

def box5674_3_gram8 : Tree 12 := .split 5 0xa1b3a193a063a697a397 1 9 (38941188872765) box5674_3_gram9 box5674_3_gram10
private theorem box5674_3_gram8_checked : box5674_3_gram8.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box5674_3_gram8_run box5674_3_gram8_left_eq box5674_3_gram8_right_eq box5674_3_gram9_checked box5674_3_gram10_checked

def box5674_3_gram6 : Tree 12 := .split 1 0x9063 7 9 (-181710956565045) box5674_3_gram7 box5674_3_gram8
private theorem box5674_3_gram6_checked : box5674_3_gram6.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram5_left = true :=
  Tree.checkToFrom_split_eq box5674_3_gram6_run box5674_3_gram6_left_eq box5674_3_gram6_right_eq box5674_3_gram7_checked box5674_3_gram8_checked

private def box5674_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram5_right.bind (run row5674Orientation.signs 4 0xa063a397a6939063))).map Grid.toRows)
private def box5674_3_gram11_run0 : Option (Grid 12) := box5674_3_gram11_run0Rows.map Grid.ofRows
private theorem box5674_3_gram11_run0_eq : (box5674_3_gram5_right.bind (run row5674Orientation.signs 4 0xa063a397a6939063)) = box5674_3_gram11_run0 := by decide +kernel

private theorem box5674_3_gram11_run : box5674_3_gram5_right.bind (run row5674Orientation.signs 4 0xa063a397a6939063) = box5674_3_gram11_run0 :=
  box5674_3_gram11_run0_eq

private def box5674_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram11_run0 0 0 7 9 (-181710956565045) false).map Grid.toRows)
private def box5674_3_gram11_left : Option (Grid 12) := box5674_3_gram11_leftRows.map Grid.ofRows
private theorem box5674_3_gram11_left_eq : splitChild? row5674Orientation.signs box5674_3_gram11_run0 0 0 7 9 (-181710956565045) false = box5674_3_gram11_left := by decide +kernel

private def box5674_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram11_run0 0 0 7 9 (-181710956565045) true).map Grid.toRows)
private def box5674_3_gram11_right : Option (Grid 12) := box5674_3_gram11_rightRows.map Grid.ofRows
private theorem box5674_3_gram11_right_eq : splitChild? row5674Orientation.signs box5674_3_gram11_run0 0 0 7 9 (-181710956565045) true = box5674_3_gram11_right := by decide +kernel

private def box5674_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram11_left.bind (run row5674Orientation.signs 1 0x9074))).map Grid.toRows)
private def box5674_3_gram12_run0 : Option (Grid 12) := box5674_3_gram12_run0Rows.map Grid.ofRows
private theorem box5674_3_gram12_run0_eq : (box5674_3_gram11_left.bind (run row5674Orientation.signs 1 0x9074)) = box5674_3_gram12_run0 := by decide +kernel

private theorem box5674_3_gram12_run : box5674_3_gram11_left.bind (run row5674Orientation.signs 1 0x9074) = box5674_3_gram12_run0 :=
  box5674_3_gram12_run0_eq

def box5674_3_gram12 : Tree 12 := .close 1 0x9074
private theorem box5674_3_gram12_checked : box5674_3_gram12.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram11_left = true :=
  Tree.checkToFrom_close_eq box5674_3_gram12_run (by decide +kernel)

private def box5674_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram11_right.bind (run row5674Orientation.signs 8 0xa1b3ba93b162a120b396b2a3ba93b932b2a3ba93a293b263a397a097b396b932))).map Grid.toRows)
private def box5674_3_gram13_run0 : Option (Grid 12) := box5674_3_gram13_run0Rows.map Grid.ofRows
private theorem box5674_3_gram13_run0_eq : (box5674_3_gram11_right.bind (run row5674Orientation.signs 8 0xa1b3ba93b162a120b396b2a3ba93b932b2a3ba93a293b263a397a097b396b932)) = box5674_3_gram13_run0 := by decide +kernel

private def box5674_3_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram13_run0.bind (run row5674Orientation.signs 8 0xa1b3ba93b162a120b396b2a3ba93b932))).map Grid.toRows)
private def box5674_3_gram13_run8 : Option (Grid 12) := box5674_3_gram13_run8Rows.map Grid.ofRows
private theorem box5674_3_gram13_run8_eq : (box5674_3_gram13_run0.bind (run row5674Orientation.signs 8 0xa1b3ba93b162a120b396b2a3ba93b932)) = box5674_3_gram13_run8 := by decide +kernel

private theorem box5674_3_gram13_run : box5674_3_gram11_right.bind (run row5674Orientation.signs 16 0xa1b3ba93b162a120b396b2a3ba93b932b2a3ba93a293b263a397a097b396b932) = box5674_3_gram13_run8 :=
  run_from_eq row5674Orientation.signs 8 8 0xa1b3ba93b162a120b396b2a3ba93b932b2a3ba93a293b263a397a097b396b932 box5674_3_gram13_run0_eq (box5674_3_gram13_run8_eq)

private def box5674_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram13_run8 0 0 1 9 (38941188872765) false).map Grid.toRows)
private def box5674_3_gram13_left : Option (Grid 12) := box5674_3_gram13_leftRows.map Grid.ofRows
private theorem box5674_3_gram13_left_eq : splitChild? row5674Orientation.signs box5674_3_gram13_run8 0 0 1 9 (38941188872765) false = box5674_3_gram13_left := by decide +kernel

private def box5674_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram13_run8 0 0 1 9 (38941188872765) true).map Grid.toRows)
private def box5674_3_gram13_right : Option (Grid 12) := box5674_3_gram13_rightRows.map Grid.ofRows
private theorem box5674_3_gram13_right_eq : splitChild? row5674Orientation.signs box5674_3_gram13_run8 0 0 1 9 (38941188872765) true = box5674_3_gram13_right := by decide +kernel

private def box5674_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram13_left.bind (run row5674Orientation.signs 4 0x937272a972939261))).map Grid.toRows)
private def box5674_3_gram14_run0 : Option (Grid 12) := box5674_3_gram14_run0Rows.map Grid.ofRows
private theorem box5674_3_gram14_run0_eq : (box5674_3_gram13_left.bind (run row5674Orientation.signs 4 0x937272a972939261)) = box5674_3_gram14_run0 := by decide +kernel

private theorem box5674_3_gram14_run : box5674_3_gram13_left.bind (run row5674Orientation.signs 4 0x937272a972939261) = box5674_3_gram14_run0 :=
  box5674_3_gram14_run0_eq

def box5674_3_gram14 : Tree 12 := .close 4 0x937272a972939261
private theorem box5674_3_gram14_checked : box5674_3_gram14.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box5674_3_gram14_run (by decide +kernel)

private def box5674_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram13_right.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3ba52952151a9a295a2b351b3b2a395a2ba52a132a2b3a193a2919261))).map Grid.toRows)
private def box5674_3_gram15_run0 : Option (Grid 12) := box5674_3_gram15_run0Rows.map Grid.ofRows
private theorem box5674_3_gram15_run0_eq : (box5674_3_gram13_right.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3ba52952151a9a295a2b351b3b2a395a2ba52a132a2b3a193a2919261)) = box5674_3_gram15_run0 := by decide +kernel

private def box5674_3_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram15_run0.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3ba52952151a9a295a2b351b3))).map Grid.toRows)
private def box5674_3_gram15_run8 : Option (Grid 12) := box5674_3_gram15_run8Rows.map Grid.ofRows
private theorem box5674_3_gram15_run8_eq : (box5674_3_gram15_run0.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3ba52952151a9a295a2b351b3)) = box5674_3_gram15_run8 := by decide +kernel

private def box5674_3_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram15_run8.bind (run row5674Orientation.signs 1 0x92a5))).map Grid.toRows)
private def box5674_3_gram15_run16 : Option (Grid 12) := box5674_3_gram15_run16Rows.map Grid.ofRows
private theorem box5674_3_gram15_run16_eq : (box5674_3_gram15_run8.bind (run row5674Orientation.signs 1 0x92a5)) = box5674_3_gram15_run16 := by decide +kernel

private theorem box5674_3_gram15_run : box5674_3_gram13_right.bind (run row5674Orientation.signs 17 0x92a5a2b3b2a3ba52952151a9a295a2b351b3b2a395a2ba52a132a2b3a193a2919261) = box5674_3_gram15_run16 :=
  run_from_eq row5674Orientation.signs 8 9 0x92a5a2b3b2a3ba52952151a9a295a2b351b3b2a395a2ba52a132a2b3a193a2919261 box5674_3_gram15_run0_eq (run_from_eq row5674Orientation.signs 8 1 0x92a5a2b3b2a3ba52952151a9a295a2b351b3 box5674_3_gram15_run8_eq (box5674_3_gram15_run16_eq))

def box5674_3_gram15 : Tree 12 := .close 17 0x92a5a2b3b2a3ba52952151a9a295a2b351b3b2a395a2ba52a132a2b3a193a2919261
private theorem box5674_3_gram15_checked : box5674_3_gram15.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box5674_3_gram15_run (by decide +kernel)

def box5674_3_gram13 : Tree 12 := .split 16 0xa1b3ba93b162a120b396b2a3ba93b932b2a3ba93a293b263a397a097b396b932 1 9 (38941188872765) box5674_3_gram14 box5674_3_gram15
private theorem box5674_3_gram13_checked : box5674_3_gram13.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram11_right = true :=
  Tree.checkToFrom_split_eq box5674_3_gram13_run box5674_3_gram13_left_eq box5674_3_gram13_right_eq box5674_3_gram14_checked box5674_3_gram15_checked

def box5674_3_gram11 : Tree 12 := .split 4 0xa063a397a6939063 7 9 (-181710956565045) box5674_3_gram12 box5674_3_gram13
private theorem box5674_3_gram11_checked : box5674_3_gram11.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box5674_3_gram11_run box5674_3_gram11_left_eq box5674_3_gram11_right_eq box5674_3_gram12_checked box5674_3_gram13_checked

def box5674_3_gram5 : Tree 12 := .split 0 0x0 3 9 (-167489247583308) box5674_3_gram6 box5674_3_gram11
private theorem box5674_3_gram5_checked : box5674_3_gram5.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box5674_3_gram5_run box5674_3_gram5_left_eq box5674_3_gram5_right_eq box5674_3_gram6_checked box5674_3_gram11_checked

private def box5674_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram4_right.bind (run row5674Orientation.signs 7 0x8192824142904031906343919321))).map Grid.toRows)
private def box5674_3_gram16_run0 : Option (Grid 12) := box5674_3_gram16_run0Rows.map Grid.ofRows
private theorem box5674_3_gram16_run0_eq : (box5674_3_gram4_right.bind (run row5674Orientation.signs 7 0x8192824142904031906343919321)) = box5674_3_gram16_run0 := by decide +kernel

private theorem box5674_3_gram16_run : box5674_3_gram4_right.bind (run row5674Orientation.signs 7 0x8192824142904031906343919321) = box5674_3_gram16_run0 :=
  box5674_3_gram16_run0_eq

private def box5674_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram16_run0 0 0 3 9 (-158920169016973) false).map Grid.toRows)
private def box5674_3_gram16_left : Option (Grid 12) := box5674_3_gram16_leftRows.map Grid.ofRows
private theorem box5674_3_gram16_left_eq : splitChild? row5674Orientation.signs box5674_3_gram16_run0 0 0 3 9 (-158920169016973) false = box5674_3_gram16_left := by decide +kernel

private def box5674_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram16_run0 0 0 3 9 (-158920169016973) true).map Grid.toRows)
private def box5674_3_gram16_right : Option (Grid 12) := box5674_3_gram16_rightRows.map Grid.ofRows
private theorem box5674_3_gram16_right_eq : splitChild? row5674Orientation.signs box5674_3_gram16_run0 0 0 3 9 (-158920169016973) true = box5674_3_gram16_right := by decide +kernel

private def box5674_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram16_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_3_gram17_run0 : Option (Grid 12) := box5674_3_gram17_run0Rows.map Grid.ofRows
private theorem box5674_3_gram17_run0_eq : (box5674_3_gram16_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_3_gram17_run0 := by decide +kernel

private theorem box5674_3_gram17_run : box5674_3_gram16_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_3_gram17_run0 :=
  box5674_3_gram17_run0_eq

def box5674_3_gram17 : Tree 12 := .close 1 0x9031
private theorem box5674_3_gram17_checked : box5674_3_gram17.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram16_left = true :=
  Tree.checkToFrom_close_eq box5674_3_gram17_run (by decide +kernel)

private def box5674_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram16_right.bind (run row5674Orientation.signs 8 0x321021b6b184b430b031b1848192b162b0628291b470b2a3ba93b793b062b9329870b396a2958074b2a3b9328041749095b8a2b3b2a3ba93a293b932409182414290a397b396b2939063b932))).map Grid.toRows)
private def box5674_3_gram18_run0 : Option (Grid 12) := box5674_3_gram18_run0Rows.map Grid.ofRows
private theorem box5674_3_gram18_run0_eq : (box5674_3_gram16_right.bind (run row5674Orientation.signs 8 0x321021b6b184b430b031b1848192b162b0628291b470b2a3ba93b793b062b9329870b396a2958074b2a3b9328041749095b8a2b3b2a3ba93a293b932409182414290a397b396b2939063b932)) = box5674_3_gram18_run0 := by decide +kernel

private def box5674_3_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram18_run0.bind (run row5674Orientation.signs 8 0x321021b6b184b430b031b1848192b162b0628291b470b2a3ba93b793b062b9329870b396a2958074b2a3b9328041749095b8a2b3b2a3ba93a293b932))).map Grid.toRows)
private def box5674_3_gram18_run8 : Option (Grid 12) := box5674_3_gram18_run8Rows.map Grid.ofRows
private theorem box5674_3_gram18_run8_eq : (box5674_3_gram18_run0.bind (run row5674Orientation.signs 8 0x321021b6b184b430b031b1848192b162b0628291b470b2a3ba93b793b062b9329870b396a2958074b2a3b9328041749095b8a2b3b2a3ba93a293b932)) = box5674_3_gram18_run8 := by decide +kernel

private def box5674_3_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram18_run8.bind (run row5674Orientation.signs 8 0x321021b6b184b430b031b1848192b162b0628291b470b2a3ba93b793b062b9329870b396a2958074b2a3b932))).map Grid.toRows)
private def box5674_3_gram18_run16 : Option (Grid 12) := box5674_3_gram18_run16Rows.map Grid.ofRows
private theorem box5674_3_gram18_run16_eq : (box5674_3_gram18_run8.bind (run row5674Orientation.signs 8 0x321021b6b184b430b031b1848192b162b0628291b470b2a3ba93b793b062b9329870b396a2958074b2a3b932)) = box5674_3_gram18_run16 := by decide +kernel

private def box5674_3_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram18_run16.bind (run row5674Orientation.signs 8 0x321021b6b184b430b031b1848192b162b0628291b470b2a3ba93b793))).map Grid.toRows)
private def box5674_3_gram18_run24 : Option (Grid 12) := box5674_3_gram18_run24Rows.map Grid.ofRows
private theorem box5674_3_gram18_run24_eq : (box5674_3_gram18_run16.bind (run row5674Orientation.signs 8 0x321021b6b184b430b031b1848192b162b0628291b470b2a3ba93b793)) = box5674_3_gram18_run24 := by decide +kernel

private def box5674_3_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram18_run24.bind (run row5674Orientation.signs 6 0x321021b6b184b430b031b184))).map Grid.toRows)
private def box5674_3_gram18_run32 : Option (Grid 12) := box5674_3_gram18_run32Rows.map Grid.ofRows
private theorem box5674_3_gram18_run32_eq : (box5674_3_gram18_run24.bind (run row5674Orientation.signs 6 0x321021b6b184b430b031b184)) = box5674_3_gram18_run32 := by decide +kernel

private theorem box5674_3_gram18_run : box5674_3_gram16_right.bind (run row5674Orientation.signs 38 0x321021b6b184b430b031b1848192b162b0628291b470b2a3ba93b793b062b9329870b396a2958074b2a3b9328041749095b8a2b3b2a3ba93a293b932409182414290a397b396b2939063b932) = box5674_3_gram18_run32 :=
  run_from_eq row5674Orientation.signs 8 30 0x321021b6b184b430b031b1848192b162b0628291b470b2a3ba93b793b062b9329870b396a2958074b2a3b9328041749095b8a2b3b2a3ba93a293b932409182414290a397b396b2939063b932 box5674_3_gram18_run0_eq (run_from_eq row5674Orientation.signs 8 22 0x321021b6b184b430b031b1848192b162b0628291b470b2a3ba93b793b062b9329870b396a2958074b2a3b9328041749095b8a2b3b2a3ba93a293b932 box5674_3_gram18_run8_eq (run_from_eq row5674Orientation.signs 8 14 0x321021b6b184b430b031b1848192b162b0628291b470b2a3ba93b793b062b9329870b396a2958074b2a3b932 box5674_3_gram18_run16_eq (run_from_eq row5674Orientation.signs 8 6 0x321021b6b184b430b031b1848192b162b0628291b470b2a3ba93b793 box5674_3_gram18_run24_eq (box5674_3_gram18_run32_eq))))

def box5674_3_gram18 : Tree 12 := .close 38 0x321021b6b184b430b031b1848192b162b0628291b470b2a3ba93b793b062b9329870b396a2958074b2a3b9328041749095b8a2b3b2a3ba93a293b932409182414290a397b396b2939063b932
private theorem box5674_3_gram18_checked : box5674_3_gram18.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram16_right = true :=
  Tree.checkToFrom_close_eq box5674_3_gram18_run (by decide +kernel)

def box5674_3_gram16 : Tree 12 := .split 7 0x8192824142904031906343919321 3 9 (-158920169016973) box5674_3_gram17 box5674_3_gram18
private theorem box5674_3_gram16_checked : box5674_3_gram16.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box5674_3_gram16_run box5674_3_gram16_left_eq box5674_3_gram16_right_eq box5674_3_gram17_checked box5674_3_gram18_checked

def box5674_3_gram4 : Tree 12 := .split 2 0x98a7a397 1 9 (61054112588889) box5674_3_gram5 box5674_3_gram16
private theorem box5674_3_gram4_checked : box5674_3_gram4.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box5674_3_gram4_run box5674_3_gram4_left_eq box5674_3_gram4_right_eq box5674_3_gram5_checked box5674_3_gram16_checked

private theorem box5674_3_gram19_run : box5674_3_gram3_right.bind (run row5674Orientation.signs 0 0x0) = box5674_3_gram3_right :=
  run_from_zero row5674Orientation.signs 0 box5674_3_gram3_right

private def box5674_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram3_right 0 0 1 9 (61054112588889) false).map Grid.toRows)
private def box5674_3_gram19_left : Option (Grid 12) := box5674_3_gram19_leftRows.map Grid.ofRows
private theorem box5674_3_gram19_left_eq : splitChild? row5674Orientation.signs box5674_3_gram3_right 0 0 1 9 (61054112588889) false = box5674_3_gram19_left := by decide +kernel

private def box5674_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram3_right 0 0 1 9 (61054112588889) true).map Grid.toRows)
private def box5674_3_gram19_right : Option (Grid 12) := box5674_3_gram19_rightRows.map Grid.ofRows
private theorem box5674_3_gram19_right_eq : splitChild? row5674Orientation.signs box5674_3_gram3_right 0 0 1 9 (61054112588889) true = box5674_3_gram19_right := by decide +kernel

private def box5674_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram19_left.bind (run row5674Orientation.signs 1 0x9261))).map Grid.toRows)
private def box5674_3_gram20_run0 : Option (Grid 12) := box5674_3_gram20_run0Rows.map Grid.ofRows
private theorem box5674_3_gram20_run0_eq : (box5674_3_gram19_left.bind (run row5674Orientation.signs 1 0x9261)) = box5674_3_gram20_run0 := by decide +kernel

private theorem box5674_3_gram20_run : box5674_3_gram19_left.bind (run row5674Orientation.signs 1 0x9261) = box5674_3_gram20_run0 :=
  box5674_3_gram20_run0_eq

private def box5674_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram20_run0 0 0 3 9 (-167489247583308) false).map Grid.toRows)
private def box5674_3_gram20_left : Option (Grid 12) := box5674_3_gram20_leftRows.map Grid.ofRows
private theorem box5674_3_gram20_left_eq : splitChild? row5674Orientation.signs box5674_3_gram20_run0 0 0 3 9 (-167489247583308) false = box5674_3_gram20_left := by decide +kernel

private def box5674_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram20_run0 0 0 3 9 (-167489247583308) true).map Grid.toRows)
private def box5674_3_gram20_right : Option (Grid 12) := box5674_3_gram20_rightRows.map Grid.ofRows
private theorem box5674_3_gram20_right_eq : splitChild? row5674Orientation.signs box5674_3_gram20_run0 0 0 3 9 (-167489247583308) true = box5674_3_gram20_right := by decide +kernel

private def box5674_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram20_left.bind (run row5674Orientation.signs 8 0x4031729072a943919261903191737163a063a697a39776939063))).map Grid.toRows)
private def box5674_3_gram21_run0 : Option (Grid 12) := box5674_3_gram21_run0Rows.map Grid.ofRows
private theorem box5674_3_gram21_run0_eq : (box5674_3_gram20_left.bind (run row5674Orientation.signs 8 0x4031729072a943919261903191737163a063a697a39776939063)) = box5674_3_gram21_run0 := by decide +kernel

private def box5674_3_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram21_run0.bind (run row5674Orientation.signs 5 0x4031729072a943919261))).map Grid.toRows)
private def box5674_3_gram21_run8 : Option (Grid 12) := box5674_3_gram21_run8Rows.map Grid.ofRows
private theorem box5674_3_gram21_run8_eq : (box5674_3_gram21_run0.bind (run row5674Orientation.signs 5 0x4031729072a943919261)) = box5674_3_gram21_run8 := by decide +kernel

private theorem box5674_3_gram21_run : box5674_3_gram20_left.bind (run row5674Orientation.signs 13 0x4031729072a943919261903191737163a063a697a39776939063) = box5674_3_gram21_run8 :=
  run_from_eq row5674Orientation.signs 8 5 0x4031729072a943919261903191737163a063a697a39776939063 box5674_3_gram21_run0_eq (box5674_3_gram21_run8_eq)

private def box5674_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram21_run8 0 0 7 9 (-134601616162645) false).map Grid.toRows)
private def box5674_3_gram21_left : Option (Grid 12) := box5674_3_gram21_leftRows.map Grid.ofRows
private theorem box5674_3_gram21_left_eq : splitChild? row5674Orientation.signs box5674_3_gram21_run8 0 0 7 9 (-134601616162645) false = box5674_3_gram21_left := by decide +kernel

private def box5674_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram21_run8 0 0 7 9 (-134601616162645) true).map Grid.toRows)
private def box5674_3_gram21_right : Option (Grid 12) := box5674_3_gram21_rightRows.map Grid.ofRows
private theorem box5674_3_gram21_right_eq : splitChild? row5674Orientation.signs box5674_3_gram21_run8 0 0 7 9 (-134601616162645) true = box5674_3_gram21_right := by decide +kernel

private def box5674_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram21_left.bind (run row5674Orientation.signs 8 0x21b6b184b2438192b432b291829142919261219098704270423072a9b1844093917371929072b43242919261804190317490429072a9a29581949173804395a2719272a998a7a2978276))).map Grid.toRows)
private def box5674_3_gram22_run0 : Option (Grid 12) := box5674_3_gram22_run0Rows.map Grid.ofRows
private theorem box5674_3_gram22_run0_eq : (box5674_3_gram21_left.bind (run row5674Orientation.signs 8 0x21b6b184b2438192b432b291829142919261219098704270423072a9b1844093917371929072b43242919261804190317490429072a9a29581949173804395a2719272a998a7a2978276)) = box5674_3_gram22_run0 := by decide +kernel

private def box5674_3_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram22_run0.bind (run row5674Orientation.signs 8 0x21b6b184b2438192b432b291829142919261219098704270423072a9b1844093917371929072b43242919261804190317490429072a9a2958194))).map Grid.toRows)
private def box5674_3_gram22_run8 : Option (Grid 12) := box5674_3_gram22_run8Rows.map Grid.ofRows
private theorem box5674_3_gram22_run8_eq : (box5674_3_gram22_run0.bind (run row5674Orientation.signs 8 0x21b6b184b2438192b432b291829142919261219098704270423072a9b1844093917371929072b43242919261804190317490429072a9a2958194)) = box5674_3_gram22_run8 := by decide +kernel

private def box5674_3_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram22_run8.bind (run row5674Orientation.signs 8 0x21b6b184b2438192b432b291829142919261219098704270423072a9b1844093917371929072b4324291))).map Grid.toRows)
private def box5674_3_gram22_run16 : Option (Grid 12) := box5674_3_gram22_run16Rows.map Grid.ofRows
private theorem box5674_3_gram22_run16_eq : (box5674_3_gram22_run8.bind (run row5674Orientation.signs 8 0x21b6b184b2438192b432b291829142919261219098704270423072a9b1844093917371929072b4324291)) = box5674_3_gram22_run16 := by decide +kernel

private def box5674_3_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram22_run16.bind (run row5674Orientation.signs 8 0x21b6b184b2438192b432b2918291429192612190987042704230))).map Grid.toRows)
private def box5674_3_gram22_run24 : Option (Grid 12) := box5674_3_gram22_run24Rows.map Grid.ofRows
private theorem box5674_3_gram22_run24_eq : (box5674_3_gram22_run16.bind (run row5674Orientation.signs 8 0x21b6b184b2438192b432b2918291429192612190987042704230)) = box5674_3_gram22_run24 := by decide +kernel

private def box5674_3_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram22_run24.bind (run row5674Orientation.signs 5 0x21b6b184b2438192b432))).map Grid.toRows)
private def box5674_3_gram22_run32 : Option (Grid 12) := box5674_3_gram22_run32Rows.map Grid.ofRows
private theorem box5674_3_gram22_run32_eq : (box5674_3_gram22_run24.bind (run row5674Orientation.signs 5 0x21b6b184b2438192b432)) = box5674_3_gram22_run32 := by decide +kernel

private theorem box5674_3_gram22_run : box5674_3_gram21_left.bind (run row5674Orientation.signs 37 0x21b6b184b2438192b432b291829142919261219098704270423072a9b1844093917371929072b43242919261804190317490429072a9a29581949173804395a2719272a998a7a2978276) = box5674_3_gram22_run32 :=
  run_from_eq row5674Orientation.signs 8 29 0x21b6b184b2438192b432b291829142919261219098704270423072a9b1844093917371929072b43242919261804190317490429072a9a29581949173804395a2719272a998a7a2978276 box5674_3_gram22_run0_eq (run_from_eq row5674Orientation.signs 8 21 0x21b6b184b2438192b432b291829142919261219098704270423072a9b1844093917371929072b43242919261804190317490429072a9a2958194 box5674_3_gram22_run8_eq (run_from_eq row5674Orientation.signs 8 13 0x21b6b184b2438192b432b291829142919261219098704270423072a9b1844093917371929072b4324291 box5674_3_gram22_run16_eq (run_from_eq row5674Orientation.signs 8 5 0x21b6b184b2438192b432b2918291429192612190987042704230 box5674_3_gram22_run24_eq (box5674_3_gram22_run32_eq))))

def box5674_3_gram22 : Tree 12 := .close 37 0x21b6b184b2438192b432b291829142919261219098704270423072a9b1844093917371929072b43242919261804190317490429072a9a29581949173804395a2719272a998a7a2978276
private theorem box5674_3_gram22_checked : box5674_3_gram22.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram21_left = true :=
  Tree.checkToFrom_close_eq box5674_3_gram22_run (by decide +kernel)

private def box5674_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram21_right.bind (run row5674Orientation.signs 8 0x972072a59072759072a9a29595a250a2a092a291a176a295a173a16395a2a697a397a297a09776939073))).map Grid.toRows)
private def box5674_3_gram23_run0 : Option (Grid 12) := box5674_3_gram23_run0Rows.map Grid.ofRows
private theorem box5674_3_gram23_run0_eq : (box5674_3_gram21_right.bind (run row5674Orientation.signs 8 0x972072a59072759072a9a29595a250a2a092a291a176a295a173a16395a2a697a397a297a09776939073)) = box5674_3_gram23_run0 := by decide +kernel

private def box5674_3_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram23_run0.bind (run row5674Orientation.signs 8 0x972072a59072759072a9a29595a250a2a092a291a176a295a173))).map Grid.toRows)
private def box5674_3_gram23_run8 : Option (Grid 12) := box5674_3_gram23_run8Rows.map Grid.ofRows
private theorem box5674_3_gram23_run8_eq : (box5674_3_gram23_run0.bind (run row5674Orientation.signs 8 0x972072a59072759072a9a29595a250a2a092a291a176a295a173)) = box5674_3_gram23_run8 := by decide +kernel

private def box5674_3_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram23_run8.bind (run row5674Orientation.signs 5 0x972072a59072759072a9))).map Grid.toRows)
private def box5674_3_gram23_run16 : Option (Grid 12) := box5674_3_gram23_run16Rows.map Grid.ofRows
private theorem box5674_3_gram23_run16_eq : (box5674_3_gram23_run8.bind (run row5674Orientation.signs 5 0x972072a59072759072a9)) = box5674_3_gram23_run16 := by decide +kernel

private theorem box5674_3_gram23_run : box5674_3_gram21_right.bind (run row5674Orientation.signs 21 0x972072a59072759072a9a29595a250a2a092a291a176a295a173a16395a2a697a397a297a09776939073) = box5674_3_gram23_run16 :=
  run_from_eq row5674Orientation.signs 8 13 0x972072a59072759072a9a29595a250a2a092a291a176a295a173a16395a2a697a397a297a09776939073 box5674_3_gram23_run0_eq (run_from_eq row5674Orientation.signs 8 5 0x972072a59072759072a9a29595a250a2a092a291a176a295a173 box5674_3_gram23_run8_eq (box5674_3_gram23_run16_eq))

def box5674_3_gram23 : Tree 12 := .close 21 0x972072a59072759072a9a29595a250a2a092a291a176a295a173a16395a2a697a397a297a09776939073
private theorem box5674_3_gram23_checked : box5674_3_gram23.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram21_right = true :=
  Tree.checkToFrom_close_eq box5674_3_gram23_run (by decide +kernel)

def box5674_3_gram21 : Tree 12 := .split 13 0x4031729072a943919261903191737163a063a697a39776939063 7 9 (-134601616162645) box5674_3_gram22 box5674_3_gram23
private theorem box5674_3_gram21_checked : box5674_3_gram21.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram20_left = true :=
  Tree.checkToFrom_split_eq box5674_3_gram21_run box5674_3_gram21_left_eq box5674_3_gram21_right_eq box5674_3_gram22_checked box5674_3_gram23_checked

private def box5674_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram20_right.bind (run row5674Orientation.signs 8 0xb263b396b932b263b396b932b263b396a063b932a697a39782767693b29372939063))).map Grid.toRows)
private def box5674_3_gram24_run0 : Option (Grid 12) := box5674_3_gram24_run0Rows.map Grid.ofRows
private theorem box5674_3_gram24_run0_eq : (box5674_3_gram20_right.bind (run row5674Orientation.signs 8 0xb263b396b932b263b396b932b263b396a063b932a697a39782767693b29372939063)) = box5674_3_gram24_run0 := by decide +kernel

private def box5674_3_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram24_run0.bind (run row5674Orientation.signs 8 0xb263b396b932b263b396b932b263b396a063))).map Grid.toRows)
private def box5674_3_gram24_run8 : Option (Grid 12) := box5674_3_gram24_run8Rows.map Grid.ofRows
private theorem box5674_3_gram24_run8_eq : (box5674_3_gram24_run0.bind (run row5674Orientation.signs 8 0xb263b396b932b263b396b932b263b396a063)) = box5674_3_gram24_run8 := by decide +kernel

private def box5674_3_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram24_run8.bind (run row5674Orientation.signs 1 0xb263))).map Grid.toRows)
private def box5674_3_gram24_run16 : Option (Grid 12) := box5674_3_gram24_run16Rows.map Grid.ofRows
private theorem box5674_3_gram24_run16_eq : (box5674_3_gram24_run8.bind (run row5674Orientation.signs 1 0xb263)) = box5674_3_gram24_run16 := by decide +kernel

private theorem box5674_3_gram24_run : box5674_3_gram20_right.bind (run row5674Orientation.signs 17 0xb263b396b932b263b396b932b263b396a063b932a697a39782767693b29372939063) = box5674_3_gram24_run16 :=
  run_from_eq row5674Orientation.signs 8 9 0xb263b396b932b263b396b932b263b396a063b932a697a39782767693b29372939063 box5674_3_gram24_run0_eq (run_from_eq row5674Orientation.signs 8 1 0xb263b396b932b263b396b932b263b396a063 box5674_3_gram24_run8_eq (box5674_3_gram24_run16_eq))

private def box5674_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram24_run16 0 0 7 9 (-134601616162645) false).map Grid.toRows)
private def box5674_3_gram24_left : Option (Grid 12) := box5674_3_gram24_leftRows.map Grid.ofRows
private theorem box5674_3_gram24_left_eq : splitChild? row5674Orientation.signs box5674_3_gram24_run16 0 0 7 9 (-134601616162645) false = box5674_3_gram24_left := by decide +kernel

private def box5674_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram24_run16 0 0 7 9 (-134601616162645) true).map Grid.toRows)
private def box5674_3_gram24_right : Option (Grid 12) := box5674_3_gram24_rightRows.map Grid.ofRows
private theorem box5674_3_gram24_right_eq : splitChild? row5674Orientation.signs box5674_3_gram24_run16 0 0 7 9 (-134601616162645) true = box5674_3_gram24_right := by decide +kernel

private def box5674_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram24_left.bind (run row5674Orientation.signs 5 0xa1b3b162a120a397a097))).map Grid.toRows)
private def box5674_3_gram25_run0 : Option (Grid 12) := box5674_3_gram25_run0Rows.map Grid.ofRows
private theorem box5674_3_gram25_run0_eq : (box5674_3_gram24_left.bind (run row5674Orientation.signs 5 0xa1b3b162a120a397a097)) = box5674_3_gram25_run0 := by decide +kernel

private theorem box5674_3_gram25_run : box5674_3_gram24_left.bind (run row5674Orientation.signs 5 0xa1b3b162a120a397a097) = box5674_3_gram25_run0 :=
  box5674_3_gram25_run0_eq

private def box5674_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram25_run0 0 0 1 9 (38941188872765) false).map Grid.toRows)
private def box5674_3_gram25_left : Option (Grid 12) := box5674_3_gram25_leftRows.map Grid.ofRows
private theorem box5674_3_gram25_left_eq : splitChild? row5674Orientation.signs box5674_3_gram25_run0 0 0 1 9 (38941188872765) false = box5674_3_gram25_left := by decide +kernel

private def box5674_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram25_run0 0 0 1 9 (38941188872765) true).map Grid.toRows)
private def box5674_3_gram25_right : Option (Grid 12) := box5674_3_gram25_rightRows.map Grid.ofRows
private theorem box5674_3_gram25_right_eq : splitChild? row5674Orientation.signs box5674_3_gram25_run0 0 0 1 9 (38941188872765) true = box5674_3_gram25_right := by decide +kernel

private def box5674_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram25_left.bind (run row5674Orientation.signs 8 0x9273937272a932a9a29595a2a2919261))).map Grid.toRows)
private def box5674_3_gram26_run0 : Option (Grid 12) := box5674_3_gram26_run0Rows.map Grid.ofRows
private theorem box5674_3_gram26_run0_eq : (box5674_3_gram25_left.bind (run row5674Orientation.signs 8 0x9273937272a932a9a29595a2a2919261)) = box5674_3_gram26_run0 := by decide +kernel

private theorem box5674_3_gram26_run : box5674_3_gram25_left.bind (run row5674Orientation.signs 8 0x9273937272a932a9a29595a2a2919261) = box5674_3_gram26_run0 :=
  box5674_3_gram26_run0_eq

def box5674_3_gram26 : Tree 12 := .close 8 0x9273937272a932a9a29595a2a2919261
private theorem box5674_3_gram26_checked : box5674_3_gram26.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram25_left = true :=
  Tree.checkToFrom_close_eq box5674_3_gram26_run (by decide +kernel)

private def box5674_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram25_right.bind (run row5674Orientation.signs 8 0xb2a38192ba52a2919870b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162b932a132a291a295a1b3b2a395a2b162a132a291b396a295a1b3b2a3ba9395a2b162b932a132a291b2a3b396a295a1b3ba9395a2b162b932a132a291b396a295a1b3b2a3ba9395a2b162b932a132a295b2a3ba9395a2a291a29595a2a132a29180414031a193804343919261))).map Grid.toRows)
private def box5674_3_gram27_run0 : Option (Grid 12) := box5674_3_gram27_run0Rows.map Grid.ofRows
private theorem box5674_3_gram27_run0_eq : (box5674_3_gram25_right.bind (run row5674Orientation.signs 8 0xb2a38192ba52a2919870b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162b932a132a291a295a1b3b2a395a2b162a132a291b396a295a1b3b2a3ba9395a2b162b932a132a291b2a3b396a295a1b3ba9395a2b162b932a132a291b396a295a1b3b2a3ba9395a2b162b932a132a295b2a3ba9395a2a291a29595a2a132a29180414031a193804343919261)) = box5674_3_gram27_run0 := by decide +kernel

private def box5674_3_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram27_run0.bind (run row5674Orientation.signs 8 0xb2a38192ba52a2919870b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162b932a132a291a295a1b3b2a395a2b162a132a291b396a295a1b3b2a3ba9395a2b162b932a132a291b2a3b396a295a1b3ba9395a2b162b932a132a291b396a295a1b3b2a3ba9395a2b162b932a132a295b2a3ba9395a2a291a29595a2))).map Grid.toRows)
private def box5674_3_gram27_run8 : Option (Grid 12) := box5674_3_gram27_run8Rows.map Grid.ofRows
private theorem box5674_3_gram27_run8_eq : (box5674_3_gram27_run0.bind (run row5674Orientation.signs 8 0xb2a38192ba52a2919870b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162b932a132a291a295a1b3b2a395a2b162a132a291b396a295a1b3b2a3ba9395a2b162b932a132a291b2a3b396a295a1b3ba9395a2b162b932a132a291b396a295a1b3b2a3ba9395a2b162b932a132a295b2a3ba9395a2a291a29595a2)) = box5674_3_gram27_run8 := by decide +kernel

private def box5674_3_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram27_run8.bind (run row5674Orientation.signs 8 0xb2a38192ba52a2919870b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162b932a132a291a295a1b3b2a395a2b162a132a291b396a295a1b3b2a3ba9395a2b162b932a132a291b2a3b396a295a1b3ba9395a2b162b932a132a291b396a295a1b3b2a3ba9395a2b162b932))).map Grid.toRows)
private def box5674_3_gram27_run16 : Option (Grid 12) := box5674_3_gram27_run16Rows.map Grid.ofRows
private theorem box5674_3_gram27_run16_eq : (box5674_3_gram27_run8.bind (run row5674Orientation.signs 8 0xb2a38192ba52a2919870b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162b932a132a291a295a1b3b2a395a2b162a132a291b396a295a1b3b2a3ba9395a2b162b932a132a291b2a3b396a295a1b3ba9395a2b162b932a132a291b396a295a1b3b2a3ba9395a2b162b932)) = box5674_3_gram27_run16 := by decide +kernel

private def box5674_3_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram27_run16.bind (run row5674Orientation.signs 8 0xb2a38192ba52a2919870b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162b932a132a291a295a1b3b2a395a2b162a132a291b396a295a1b3b2a3ba9395a2b162b932a132a291b2a3b396a295a1b3ba9395a2b162b932a132a291))).map Grid.toRows)
private def box5674_3_gram27_run24 : Option (Grid 12) := box5674_3_gram27_run24Rows.map Grid.ofRows
private theorem box5674_3_gram27_run24_eq : (box5674_3_gram27_run16.bind (run row5674Orientation.signs 8 0xb2a38192ba52a2919870b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162b932a132a291a295a1b3b2a395a2b162a132a291b396a295a1b3b2a3ba9395a2b162b932a132a291b2a3b396a295a1b3ba9395a2b162b932a132a291)) = box5674_3_gram27_run24 := by decide +kernel

private def box5674_3_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram27_run24.bind (run row5674Orientation.signs 8 0xb2a38192ba52a2919870b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162b932a132a291a295a1b3b2a395a2b162a132a291b396a295a1b3b2a3ba9395a2b162b932a132a291b2a3b396))).map Grid.toRows)
private def box5674_3_gram27_run32 : Option (Grid 12) := box5674_3_gram27_run32Rows.map Grid.ofRows
private theorem box5674_3_gram27_run32_eq : (box5674_3_gram27_run24.bind (run row5674Orientation.signs 8 0xb2a38192ba52a2919870b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162b932a132a291a295a1b3b2a395a2b162a132a291b396a295a1b3b2a3ba9395a2b162b932a132a291b2a3b396)) = box5674_3_gram27_run32 := by decide +kernel

private def box5674_3_gram27_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram27_run32.bind (run row5674Orientation.signs 8 0xb2a38192ba52a2919870b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162b932a132a291a295a1b3b2a395a2b162a132a291b396a295a1b3b2a3))).map Grid.toRows)
private def box5674_3_gram27_run40 : Option (Grid 12) := box5674_3_gram27_run40Rows.map Grid.ofRows
private theorem box5674_3_gram27_run40_eq : (box5674_3_gram27_run32.bind (run row5674Orientation.signs 8 0xb2a38192ba52a2919870b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162b932a132a291a295a1b3b2a395a2b162a132a291b396a295a1b3b2a3)) = box5674_3_gram27_run40 := by decide +kernel

private def box5674_3_gram27_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram27_run40.bind (run row5674Orientation.signs 8 0xb2a38192ba52a2919870b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162b932a132a291a295a1b3b2a3))).map Grid.toRows)
private def box5674_3_gram27_run48 : Option (Grid 12) := box5674_3_gram27_run48Rows.map Grid.ofRows
private theorem box5674_3_gram27_run48_eq : (box5674_3_gram27_run40.bind (run row5674Orientation.signs 8 0xb2a38192ba52a2919870b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162b932a132a291a295a1b3b2a3)) = box5674_3_gram27_run48 := by decide +kernel

private def box5674_3_gram27_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram27_run48.bind (run row5674Orientation.signs 8 0xb2a38192ba52a2919870b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a3))).map Grid.toRows)
private def box5674_3_gram27_run56 : Option (Grid 12) := box5674_3_gram27_run56Rows.map Grid.ofRows
private theorem box5674_3_gram27_run56_eq : (box5674_3_gram27_run48.bind (run row5674Orientation.signs 8 0xb2a38192ba52a2919870b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a3)) = box5674_3_gram27_run56 := by decide +kernel

private def box5674_3_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram27_run56.bind (run row5674Orientation.signs 8 0xb2a38192ba52a2919870b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162))).map Grid.toRows)
private def box5674_3_gram27_run64 : Option (Grid 12) := box5674_3_gram27_run64Rows.map Grid.ofRows
private theorem box5674_3_gram27_run64_eq : (box5674_3_gram27_run56.bind (run row5674Orientation.signs 8 0xb2a38192ba52a2919870b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162)) = box5674_3_gram27_run64 := by decide +kernel

private def box5674_3_gram27_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram27_run64.bind (run row5674Orientation.signs 8 0xb2a38192ba52a2919870b396a295a1b3b2a395a2b162ba52b932))).map Grid.toRows)
private def box5674_3_gram27_run72 : Option (Grid 12) := box5674_3_gram27_run72Rows.map Grid.ofRows
private theorem box5674_3_gram27_run72_eq : (box5674_3_gram27_run64.bind (run row5674Orientation.signs 8 0xb2a38192ba52a2919870b396a295a1b3b2a395a2b162ba52b932)) = box5674_3_gram27_run72 := by decide +kernel

private def box5674_3_gram27_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram27_run72.bind (run row5674Orientation.signs 5 0xb2a38192ba52a2919870))).map Grid.toRows)
private def box5674_3_gram27_run80 : Option (Grid 12) := box5674_3_gram27_run80Rows.map Grid.ofRows
private theorem box5674_3_gram27_run80_eq : (box5674_3_gram27_run72.bind (run row5674Orientation.signs 5 0xb2a38192ba52a2919870)) = box5674_3_gram27_run80 := by decide +kernel

private theorem box5674_3_gram27_run : box5674_3_gram25_right.bind (run row5674Orientation.signs 85 0xb2a38192ba52a2919870b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162b932a132a291a295a1b3b2a395a2b162a132a291b396a295a1b3b2a3ba9395a2b162b932a132a291b2a3b396a295a1b3ba9395a2b162b932a132a291b396a295a1b3b2a3ba9395a2b162b932a132a295b2a3ba9395a2a291a29595a2a132a29180414031a193804343919261) = box5674_3_gram27_run80 :=
  run_from_eq row5674Orientation.signs 8 77 0xb2a38192ba52a2919870b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162b932a132a291a295a1b3b2a395a2b162a132a291b396a295a1b3b2a3ba9395a2b162b932a132a291b2a3b396a295a1b3ba9395a2b162b932a132a291b396a295a1b3b2a3ba9395a2b162b932a132a295b2a3ba9395a2a291a29595a2a132a29180414031a193804343919261 box5674_3_gram27_run0_eq (run_from_eq row5674Orientation.signs 8 69 0xb2a38192ba52a2919870b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162b932a132a291a295a1b3b2a395a2b162a132a291b396a295a1b3b2a3ba9395a2b162b932a132a291b2a3b396a295a1b3ba9395a2b162b932a132a291b396a295a1b3b2a3ba9395a2b162b932a132a295b2a3ba9395a2a291a29595a2 box5674_3_gram27_run8_eq (run_from_eq row5674Orientation.signs 8 61 0xb2a38192ba52a2919870b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162b932a132a291a295a1b3b2a395a2b162a132a291b396a295a1b3b2a3ba9395a2b162b932a132a291b2a3b396a295a1b3ba9395a2b162b932a132a291b396a295a1b3b2a3ba9395a2b162b932 box5674_3_gram27_run16_eq (run_from_eq row5674Orientation.signs 8 53 0xb2a38192ba52a2919870b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162b932a132a291a295a1b3b2a395a2b162a132a291b396a295a1b3b2a3ba9395a2b162b932a132a291b2a3b396a295a1b3ba9395a2b162b932a132a291 box5674_3_gram27_run24_eq (run_from_eq row5674Orientation.signs 8 45 0xb2a38192ba52a2919870b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162b932a132a291a295a1b3b2a395a2b162a132a291b396a295a1b3b2a3ba9395a2b162b932a132a291b2a3b396 box5674_3_gram27_run32_eq (run_from_eq row5674Orientation.signs 8 37 0xb2a38192ba52a2919870b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162b932a132a291a295a1b3b2a395a2b162a132a291b396a295a1b3b2a3 box5674_3_gram27_run40_eq (run_from_eq row5674Orientation.signs 8 29 0xb2a38192ba52a2919870b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162b932a132a291a295a1b3b2a3 box5674_3_gram27_run48_eq (run_from_eq row5674Orientation.signs 8 21 0xb2a38192ba52a2919870b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a3 box5674_3_gram27_run56_eq (run_from_eq row5674Orientation.signs 8 13 0xb2a38192ba52a2919870b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162 box5674_3_gram27_run64_eq (run_from_eq row5674Orientation.signs 8 5 0xb2a38192ba52a2919870b396a295a1b3b2a395a2b162ba52b932 box5674_3_gram27_run72_eq (box5674_3_gram27_run80_eq))))))))))

private def box5674_3_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram27_run80 0 0 3 9 (-148601057991840) false).map Grid.toRows)
private def box5674_3_gram27_left : Option (Grid 12) := box5674_3_gram27_leftRows.map Grid.ofRows
private theorem box5674_3_gram27_left_eq : splitChild? row5674Orientation.signs box5674_3_gram27_run80 0 0 3 9 (-148601057991840) false = box5674_3_gram27_left := by decide +kernel

private def box5674_3_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram27_run80 0 0 3 9 (-148601057991840) true).map Grid.toRows)
private def box5674_3_gram27_right : Option (Grid 12) := box5674_3_gram27_rightRows.map Grid.ofRows
private theorem box5674_3_gram27_right_eq : splitChild? row5674Orientation.signs box5674_3_gram27_run80 0 0 3 9 (-148601057991840) true = box5674_3_gram27_right := by decide +kernel

private def box5674_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram27_left.bind (run row5674Orientation.signs 8 0x973292b1b96132617231b9212130321072a932a921b6a295b184a2b3b2a3ba93716395a28192b162b932a2918291926121909870b430a397b396a295a1b3b2a3ba937693a19371939063804395a28192b162b062b9324391829140919031))).map Grid.toRows)
private def box5674_3_gram28_run0 : Option (Grid 12) := box5674_3_gram28_run0Rows.map Grid.ofRows
private theorem box5674_3_gram28_run0_eq : (box5674_3_gram27_left.bind (run row5674Orientation.signs 8 0x973292b1b96132617231b9212130321072a932a921b6a295b184a2b3b2a3ba93716395a28192b162b932a2918291926121909870b430a397b396a295a1b3b2a3ba937693a19371939063804395a28192b162b062b9324391829140919031)) = box5674_3_gram28_run0 := by decide +kernel

private def box5674_3_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram28_run0.bind (run row5674Orientation.signs 8 0x973292b1b96132617231b9212130321072a932a921b6a295b184a2b3b2a3ba93716395a28192b162b932a2918291926121909870b430a397b396a295a1b3b2a3ba937693a19371939063804395a2))).map Grid.toRows)
private def box5674_3_gram28_run8 : Option (Grid 12) := box5674_3_gram28_run8Rows.map Grid.ofRows
private theorem box5674_3_gram28_run8_eq : (box5674_3_gram28_run0.bind (run row5674Orientation.signs 8 0x973292b1b96132617231b9212130321072a932a921b6a295b184a2b3b2a3ba93716395a28192b162b932a2918291926121909870b430a397b396a295a1b3b2a3ba937693a19371939063804395a2)) = box5674_3_gram28_run8 := by decide +kernel

private def box5674_3_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram28_run8.bind (run row5674Orientation.signs 8 0x973292b1b96132617231b9212130321072a932a921b6a295b184a2b3b2a3ba93716395a28192b162b932a2918291926121909870b430a397b396a295a1b3))).map Grid.toRows)
private def box5674_3_gram28_run16 : Option (Grid 12) := box5674_3_gram28_run16Rows.map Grid.ofRows
private theorem box5674_3_gram28_run16_eq : (box5674_3_gram28_run8.bind (run row5674Orientation.signs 8 0x973292b1b96132617231b9212130321072a932a921b6a295b184a2b3b2a3ba93716395a28192b162b932a2918291926121909870b430a397b396a295a1b3)) = box5674_3_gram28_run16 := by decide +kernel

private def box5674_3_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram28_run16.bind (run row5674Orientation.signs 8 0x973292b1b96132617231b9212130321072a932a921b6a295b184a2b3b2a3ba93716395a28192b162b932a2918291))).map Grid.toRows)
private def box5674_3_gram28_run24 : Option (Grid 12) := box5674_3_gram28_run24Rows.map Grid.ofRows
private theorem box5674_3_gram28_run24_eq : (box5674_3_gram28_run16.bind (run row5674Orientation.signs 8 0x973292b1b96132617231b9212130321072a932a921b6a295b184a2b3b2a3ba93716395a28192b162b932a2918291)) = box5674_3_gram28_run24 := by decide +kernel

private def box5674_3_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram28_run24.bind (run row5674Orientation.signs 8 0x973292b1b96132617231b9212130321072a932a921b6a295b184a2b3b2a3))).map Grid.toRows)
private def box5674_3_gram28_run32 : Option (Grid 12) := box5674_3_gram28_run32Rows.map Grid.ofRows
private theorem box5674_3_gram28_run32_eq : (box5674_3_gram28_run24.bind (run row5674Orientation.signs 8 0x973292b1b96132617231b9212130321072a932a921b6a295b184a2b3b2a3)) = box5674_3_gram28_run32 := by decide +kernel

private def box5674_3_gram28_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram28_run32.bind (run row5674Orientation.signs 7 0x973292b1b96132617231b9212130))).map Grid.toRows)
private def box5674_3_gram28_run40 : Option (Grid 12) := box5674_3_gram28_run40Rows.map Grid.ofRows
private theorem box5674_3_gram28_run40_eq : (box5674_3_gram28_run32.bind (run row5674Orientation.signs 7 0x973292b1b96132617231b9212130)) = box5674_3_gram28_run40 := by decide +kernel

private theorem box5674_3_gram28_run : box5674_3_gram27_left.bind (run row5674Orientation.signs 47 0x973292b1b96132617231b9212130321072a932a921b6a295b184a2b3b2a3ba93716395a28192b162b932a2918291926121909870b430a397b396a295a1b3b2a3ba937693a19371939063804395a28192b162b062b9324391829140919031) = box5674_3_gram28_run40 :=
  run_from_eq row5674Orientation.signs 8 39 0x973292b1b96132617231b9212130321072a932a921b6a295b184a2b3b2a3ba93716395a28192b162b932a2918291926121909870b430a397b396a295a1b3b2a3ba937693a19371939063804395a28192b162b062b9324391829140919031 box5674_3_gram28_run0_eq (run_from_eq row5674Orientation.signs 8 31 0x973292b1b96132617231b9212130321072a932a921b6a295b184a2b3b2a3ba93716395a28192b162b932a2918291926121909870b430a397b396a295a1b3b2a3ba937693a19371939063804395a2 box5674_3_gram28_run8_eq (run_from_eq row5674Orientation.signs 8 23 0x973292b1b96132617231b9212130321072a932a921b6a295b184a2b3b2a3ba93716395a28192b162b932a2918291926121909870b430a397b396a295a1b3 box5674_3_gram28_run16_eq (run_from_eq row5674Orientation.signs 8 15 0x973292b1b96132617231b9212130321072a932a921b6a295b184a2b3b2a3ba93716395a28192b162b932a2918291 box5674_3_gram28_run24_eq (run_from_eq row5674Orientation.signs 8 7 0x973292b1b96132617231b9212130321072a932a921b6a295b184a2b3b2a3 box5674_3_gram28_run32_eq (box5674_3_gram28_run40_eq)))))

def box5674_3_gram28 : Tree 12 := .close 47 0x973292b1b96132617231b9212130321072a932a921b6a295b184a2b3b2a3ba93716395a28192b162b932a2918291926121909870b430a397b396a295a1b3b2a3ba937693a19371939063804395a28192b162b062b9324391829140919031
private theorem box5674_3_gram28_checked : box5674_3_gram28.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram27_left = true :=
  Tree.checkToFrom_close_eq box5674_3_gram28_run (by decide +kernel)

private def box5674_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram27_right.bind (run row5674Orientation.signs 8 0xa295a2b3b2a395a2b3a2ba3295212130321051a9a295a2b351b3b2a3ba9395a2b162b932a13292612130a397b3963296a2b3b2a3ba93b932))).map Grid.toRows)
private def box5674_3_gram29_run0 : Option (Grid 12) := box5674_3_gram29_run0Rows.map Grid.ofRows
private theorem box5674_3_gram29_run0_eq : (box5674_3_gram27_right.bind (run row5674Orientation.signs 8 0xa295a2b3b2a395a2b3a2ba3295212130321051a9a295a2b351b3b2a3ba9395a2b162b932a13292612130a397b3963296a2b3b2a3ba93b932)) = box5674_3_gram29_run0 := by decide +kernel

private def box5674_3_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram29_run0.bind (run row5674Orientation.signs 8 0xa295a2b3b2a395a2b3a2ba3295212130321051a9a295a2b351b3b2a3ba9395a2b162b932a1329261))).map Grid.toRows)
private def box5674_3_gram29_run8 : Option (Grid 12) := box5674_3_gram29_run8Rows.map Grid.ofRows
private theorem box5674_3_gram29_run8_eq : (box5674_3_gram29_run0.bind (run row5674Orientation.signs 8 0xa295a2b3b2a395a2b3a2ba3295212130321051a9a295a2b351b3b2a3ba9395a2b162b932a1329261)) = box5674_3_gram29_run8 := by decide +kernel

private def box5674_3_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram29_run8.bind (run row5674Orientation.signs 8 0xa295a2b3b2a395a2b3a2ba3295212130321051a9a295a2b3))).map Grid.toRows)
private def box5674_3_gram29_run16 : Option (Grid 12) := box5674_3_gram29_run16Rows.map Grid.ofRows
private theorem box5674_3_gram29_run16_eq : (box5674_3_gram29_run8.bind (run row5674Orientation.signs 8 0xa295a2b3b2a395a2b3a2ba3295212130321051a9a295a2b3)) = box5674_3_gram29_run16 := by decide +kernel

private def box5674_3_gram29_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram29_run16.bind (run row5674Orientation.signs 4 0xa295a2b3b2a395a2))).map Grid.toRows)
private def box5674_3_gram29_run24 : Option (Grid 12) := box5674_3_gram29_run24Rows.map Grid.ofRows
private theorem box5674_3_gram29_run24_eq : (box5674_3_gram29_run16.bind (run row5674Orientation.signs 4 0xa295a2b3b2a395a2)) = box5674_3_gram29_run24 := by decide +kernel

private theorem box5674_3_gram29_run : box5674_3_gram27_right.bind (run row5674Orientation.signs 28 0xa295a2b3b2a395a2b3a2ba3295212130321051a9a295a2b351b3b2a3ba9395a2b162b932a13292612130a397b3963296a2b3b2a3ba93b932) = box5674_3_gram29_run24 :=
  run_from_eq row5674Orientation.signs 8 20 0xa295a2b3b2a395a2b3a2ba3295212130321051a9a295a2b351b3b2a3ba9395a2b162b932a13292612130a397b3963296a2b3b2a3ba93b932 box5674_3_gram29_run0_eq (run_from_eq row5674Orientation.signs 8 12 0xa295a2b3b2a395a2b3a2ba3295212130321051a9a295a2b351b3b2a3ba9395a2b162b932a1329261 box5674_3_gram29_run8_eq (run_from_eq row5674Orientation.signs 8 4 0xa295a2b3b2a395a2b3a2ba3295212130321051a9a295a2b3 box5674_3_gram29_run16_eq (box5674_3_gram29_run24_eq)))

def box5674_3_gram29 : Tree 12 := .close 28 0xa295a2b3b2a395a2b3a2ba3295212130321051a9a295a2b351b3b2a3ba9395a2b162b932a13292612130a397b3963296a2b3b2a3ba93b932
private theorem box5674_3_gram29_checked : box5674_3_gram29.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram27_right = true :=
  Tree.checkToFrom_close_eq box5674_3_gram29_run (by decide +kernel)

def box5674_3_gram27 : Tree 12 := .split 85 0xb2a38192ba52a2919870b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162ba52b932a132a291b396a295a1b3b2a395a2b162b932a132a291a295a1b3b2a395a2b162a132a291b396a295a1b3b2a3ba9395a2b162b932a132a291b2a3b396a295a1b3ba9395a2b162b932a132a291b396a295a1b3b2a3ba9395a2b162b932a132a295b2a3ba9395a2a291a29595a2a132a29180414031a193804343919261 3 9 (-148601057991840) box5674_3_gram28 box5674_3_gram29
private theorem box5674_3_gram27_checked : box5674_3_gram27.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram25_right = true :=
  Tree.checkToFrom_split_eq box5674_3_gram27_run box5674_3_gram27_left_eq box5674_3_gram27_right_eq box5674_3_gram28_checked box5674_3_gram29_checked

def box5674_3_gram25 : Tree 12 := .split 5 0xa1b3b162a120a397a097 1 9 (38941188872765) box5674_3_gram26 box5674_3_gram27
private theorem box5674_3_gram25_checked : box5674_3_gram25.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram24_left = true :=
  Tree.checkToFrom_split_eq box5674_3_gram25_run box5674_3_gram25_left_eq box5674_3_gram25_right_eq box5674_3_gram26_checked box5674_3_gram27_checked

private def box5674_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram24_right.bind (run row5674Orientation.signs 8 0xa29595a2a29772a5a29595a2a29772a5a29595a2a29772a5a29595a2a29772a5a1b3b162a176b2637163a120a697a397a097b39676937293b932))).map Grid.toRows)
private def box5674_3_gram30_run0 : Option (Grid 12) := box5674_3_gram30_run0Rows.map Grid.ofRows
private theorem box5674_3_gram30_run0_eq : (box5674_3_gram24_right.bind (run row5674Orientation.signs 8 0xa29595a2a29772a5a29595a2a29772a5a29595a2a29772a5a29595a2a29772a5a1b3b162a176b2637163a120a697a397a097b39676937293b932)) = box5674_3_gram30_run0 := by decide +kernel

private def box5674_3_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram30_run0.bind (run row5674Orientation.signs 8 0xa29595a2a29772a5a29595a2a29772a5a29595a2a29772a5a29595a2a29772a5a1b3b162a176b2637163))).map Grid.toRows)
private def box5674_3_gram30_run8 : Option (Grid 12) := box5674_3_gram30_run8Rows.map Grid.ofRows
private theorem box5674_3_gram30_run8_eq : (box5674_3_gram30_run0.bind (run row5674Orientation.signs 8 0xa29595a2a29772a5a29595a2a29772a5a29595a2a29772a5a29595a2a29772a5a1b3b162a176b2637163)) = box5674_3_gram30_run8 := by decide +kernel

private def box5674_3_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram30_run8.bind (run row5674Orientation.signs 8 0xa29595a2a29772a5a29595a2a29772a5a29595a2a29772a5a295))).map Grid.toRows)
private def box5674_3_gram30_run16 : Option (Grid 12) := box5674_3_gram30_run16Rows.map Grid.ofRows
private theorem box5674_3_gram30_run16_eq : (box5674_3_gram30_run8.bind (run row5674Orientation.signs 8 0xa29595a2a29772a5a29595a2a29772a5a29595a2a29772a5a295)) = box5674_3_gram30_run16 := by decide +kernel

private def box5674_3_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram30_run16.bind (run row5674Orientation.signs 5 0xa29595a2a29772a5a295))).map Grid.toRows)
private def box5674_3_gram30_run24 : Option (Grid 12) := box5674_3_gram30_run24Rows.map Grid.ofRows
private theorem box5674_3_gram30_run24_eq : (box5674_3_gram30_run16.bind (run row5674Orientation.signs 5 0xa29595a2a29772a5a295)) = box5674_3_gram30_run24 := by decide +kernel

private theorem box5674_3_gram30_run : box5674_3_gram24_right.bind (run row5674Orientation.signs 29 0xa29595a2a29772a5a29595a2a29772a5a29595a2a29772a5a29595a2a29772a5a1b3b162a176b2637163a120a697a397a097b39676937293b932) = box5674_3_gram30_run24 :=
  run_from_eq row5674Orientation.signs 8 21 0xa29595a2a29772a5a29595a2a29772a5a29595a2a29772a5a29595a2a29772a5a1b3b162a176b2637163a120a697a397a097b39676937293b932 box5674_3_gram30_run0_eq (run_from_eq row5674Orientation.signs 8 13 0xa29595a2a29772a5a29595a2a29772a5a29595a2a29772a5a29595a2a29772a5a1b3b162a176b2637163 box5674_3_gram30_run8_eq (run_from_eq row5674Orientation.signs 8 5 0xa29595a2a29772a5a29595a2a29772a5a29595a2a29772a5a295 box5674_3_gram30_run16_eq (box5674_3_gram30_run24_eq)))

private def box5674_3_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram30_run24 0 0 1 9 (38941188872765) false).map Grid.toRows)
private def box5674_3_gram30_left : Option (Grid 12) := box5674_3_gram30_leftRows.map Grid.ofRows
private theorem box5674_3_gram30_left_eq : splitChild? row5674Orientation.signs box5674_3_gram30_run24 0 0 1 9 (38941188872765) false = box5674_3_gram30_left := by decide +kernel

private def box5674_3_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram30_run24 0 0 1 9 (38941188872765) true).map Grid.toRows)
private def box5674_3_gram30_right : Option (Grid 12) := box5674_3_gram30_rightRows.map Grid.ofRows
private theorem box5674_3_gram30_right_eq : splitChild? row5674Orientation.signs box5674_3_gram30_run24 0 0 1 9 (38941188872765) true = box5674_3_gram30_right := by decide +kernel

private def box5674_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram30_left.bind (run row5674Orientation.signs 8 0x92a5a291926195212130a120321051a93297a097a29551b37293a173906395a271929072a1326032a29192613261219072a9a176a295729395a2a29192617190))).map Grid.toRows)
private def box5674_3_gram31_run0 : Option (Grid 12) := box5674_3_gram31_run0Rows.map Grid.ofRows
private theorem box5674_3_gram31_run0_eq : (box5674_3_gram30_left.bind (run row5674Orientation.signs 8 0x92a5a291926195212130a120321051a93297a097a29551b37293a173906395a271929072a1326032a29192613261219072a9a176a295729395a2a29192617190)) = box5674_3_gram31_run0 := by decide +kernel

private def box5674_3_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram31_run0.bind (run row5674Orientation.signs 8 0x92a5a291926195212130a120321051a93297a097a29551b37293a173906395a271929072a1326032a291926132612190))).map Grid.toRows)
private def box5674_3_gram31_run8 : Option (Grid 12) := box5674_3_gram31_run8Rows.map Grid.ofRows
private theorem box5674_3_gram31_run8_eq : (box5674_3_gram31_run0.bind (run row5674Orientation.signs 8 0x92a5a291926195212130a120321051a93297a097a29551b37293a173906395a271929072a1326032a291926132612190)) = box5674_3_gram31_run8 := by decide +kernel

private def box5674_3_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram31_run8.bind (run row5674Orientation.signs 8 0x92a5a291926195212130a120321051a93297a097a29551b37293a173906395a2))).map Grid.toRows)
private def box5674_3_gram31_run16 : Option (Grid 12) := box5674_3_gram31_run16Rows.map Grid.ofRows
private theorem box5674_3_gram31_run16_eq : (box5674_3_gram31_run8.bind (run row5674Orientation.signs 8 0x92a5a291926195212130a120321051a93297a097a29551b37293a173906395a2)) = box5674_3_gram31_run16 := by decide +kernel

private def box5674_3_gram31_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram31_run16.bind (run row5674Orientation.signs 8 0x92a5a291926195212130a120321051a9))).map Grid.toRows)
private def box5674_3_gram31_run24 : Option (Grid 12) := box5674_3_gram31_run24Rows.map Grid.ofRows
private theorem box5674_3_gram31_run24_eq : (box5674_3_gram31_run16.bind (run row5674Orientation.signs 8 0x92a5a291926195212130a120321051a9)) = box5674_3_gram31_run24 := by decide +kernel

private theorem box5674_3_gram31_run : box5674_3_gram30_left.bind (run row5674Orientation.signs 32 0x92a5a291926195212130a120321051a93297a097a29551b37293a173906395a271929072a1326032a29192613261219072a9a176a295729395a2a29192617190) = box5674_3_gram31_run24 :=
  run_from_eq row5674Orientation.signs 8 24 0x92a5a291926195212130a120321051a93297a097a29551b37293a173906395a271929072a1326032a29192613261219072a9a176a295729395a2a29192617190 box5674_3_gram31_run0_eq (run_from_eq row5674Orientation.signs 8 16 0x92a5a291926195212130a120321051a93297a097a29551b37293a173906395a271929072a1326032a291926132612190 box5674_3_gram31_run8_eq (run_from_eq row5674Orientation.signs 8 8 0x92a5a291926195212130a120321051a93297a097a29551b37293a173906395a2 box5674_3_gram31_run16_eq (box5674_3_gram31_run24_eq)))

def box5674_3_gram31 : Tree 12 := .close 32 0x92a5a291926195212130a120321051a93297a097a29551b37293a173906395a271929072a1326032a29192613261219072a9a176a295729395a2a29192617190
private theorem box5674_3_gram31_checked : box5674_3_gram31.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram30_left = true :=
  Tree.checkToFrom_close_eq box5674_3_gram31_run (by decide +kernel)

private def box5674_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram30_right.bind (run row5674Orientation.signs 1 0x9261))).map Grid.toRows)
private def box5674_3_gram32_run0 : Option (Grid 12) := box5674_3_gram32_run0Rows.map Grid.ofRows
private theorem box5674_3_gram32_run0_eq : (box5674_3_gram30_right.bind (run row5674Orientation.signs 1 0x9261)) = box5674_3_gram32_run0 := by decide +kernel

private theorem box5674_3_gram32_run : box5674_3_gram30_right.bind (run row5674Orientation.signs 1 0x9261) = box5674_3_gram32_run0 :=
  box5674_3_gram32_run0_eq

private def box5674_3_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram32_run0 0 0 3 9 (-148601057991840) false).map Grid.toRows)
private def box5674_3_gram32_left : Option (Grid 12) := box5674_3_gram32_leftRows.map Grid.ofRows
private theorem box5674_3_gram32_left_eq : splitChild? row5674Orientation.signs box5674_3_gram32_run0 0 0 3 9 (-148601057991840) false = box5674_3_gram32_left := by decide +kernel

private def box5674_3_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram32_run0 0 0 3 9 (-148601057991840) true).map Grid.toRows)
private def box5674_3_gram32_right : Option (Grid 12) := box5674_3_gram32_rightRows.map Grid.ofRows
private theorem box5674_3_gram32_right_eq : splitChild? row5674Orientation.signs box5674_3_gram32_run0 0 0 3 9 (-148601057991840) true = box5674_3_gram32_right := by decide +kernel

private def box5674_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram32_left.bind (run row5674Orientation.signs 8 0x973292612130321092a7329772a5a295729395a2a291759021903210a176716395a250626032a291926132612190a176a6937693a19390639031))).map Grid.toRows)
private def box5674_3_gram33_run0 : Option (Grid 12) := box5674_3_gram33_run0Rows.map Grid.ofRows
private theorem box5674_3_gram33_run0_eq : (box5674_3_gram32_left.bind (run row5674Orientation.signs 8 0x973292612130321092a7329772a5a295729395a2a291759021903210a176716395a250626032a291926132612190a176a6937693a19390639031)) = box5674_3_gram33_run0 := by decide +kernel

private def box5674_3_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram33_run0.bind (run row5674Orientation.signs 8 0x973292612130321092a7329772a5a295729395a2a291759021903210a176716395a250626032a2919261))).map Grid.toRows)
private def box5674_3_gram33_run8 : Option (Grid 12) := box5674_3_gram33_run8Rows.map Grid.ofRows
private theorem box5674_3_gram33_run8_eq : (box5674_3_gram33_run0.bind (run row5674Orientation.signs 8 0x973292612130321092a7329772a5a295729395a2a291759021903210a176716395a250626032a2919261)) = box5674_3_gram33_run8 := by decide +kernel

private def box5674_3_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram33_run8.bind (run row5674Orientation.signs 8 0x973292612130321092a7329772a5a295729395a2a29175902190))).map Grid.toRows)
private def box5674_3_gram33_run16 : Option (Grid 12) := box5674_3_gram33_run16Rows.map Grid.ofRows
private theorem box5674_3_gram33_run16_eq : (box5674_3_gram33_run8.bind (run row5674Orientation.signs 8 0x973292612130321092a7329772a5a295729395a2a29175902190)) = box5674_3_gram33_run16 := by decide +kernel

private def box5674_3_gram33_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram33_run16.bind (run row5674Orientation.signs 5 0x973292612130321092a7))).map Grid.toRows)
private def box5674_3_gram33_run24 : Option (Grid 12) := box5674_3_gram33_run24Rows.map Grid.ofRows
private theorem box5674_3_gram33_run24_eq : (box5674_3_gram33_run16.bind (run row5674Orientation.signs 5 0x973292612130321092a7)) = box5674_3_gram33_run24 := by decide +kernel

private theorem box5674_3_gram33_run : box5674_3_gram32_left.bind (run row5674Orientation.signs 29 0x973292612130321092a7329772a5a295729395a2a291759021903210a176716395a250626032a291926132612190a176a6937693a19390639031) = box5674_3_gram33_run24 :=
  run_from_eq row5674Orientation.signs 8 21 0x973292612130321092a7329772a5a295729395a2a291759021903210a176716395a250626032a291926132612190a176a6937693a19390639031 box5674_3_gram33_run0_eq (run_from_eq row5674Orientation.signs 8 13 0x973292612130321092a7329772a5a295729395a2a291759021903210a176716395a250626032a2919261 box5674_3_gram33_run8_eq (run_from_eq row5674Orientation.signs 8 5 0x973292612130321092a7329772a5a295729395a2a29175902190 box5674_3_gram33_run16_eq (box5674_3_gram33_run24_eq)))

def box5674_3_gram33 : Tree 12 := .close 29 0x973292612130321092a7329772a5a295729395a2a291759021903210a176716395a250626032a291926132612190a176a6937693a19390639031
private theorem box5674_3_gram33_checked : box5674_3_gram33.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram32_left = true :=
  Tree.checkToFrom_close_eq box5674_3_gram33_run (by decide +kernel)

private def box5674_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram32_right.bind (run row5674Orientation.signs 8 0x72a5a295a29175907293906395a25062a1326032a291926121303210a295a1b395a2b162a13292612130a3973296b293a293))).map Grid.toRows)
private def box5674_3_gram34_run0 : Option (Grid 12) := box5674_3_gram34_run0Rows.map Grid.ofRows
private theorem box5674_3_gram34_run0_eq : (box5674_3_gram32_right.bind (run row5674Orientation.signs 8 0x72a5a295a29175907293906395a25062a1326032a291926121303210a295a1b395a2b162a13292612130a3973296b293a293)) = box5674_3_gram34_run0 := by decide +kernel

private def box5674_3_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram34_run0.bind (run row5674Orientation.signs 8 0x72a5a295a29175907293906395a25062a1326032a291926121303210a295a1b395a2))).map Grid.toRows)
private def box5674_3_gram34_run8 : Option (Grid 12) := box5674_3_gram34_run8Rows.map Grid.ofRows
private theorem box5674_3_gram34_run8_eq : (box5674_3_gram34_run0.bind (run row5674Orientation.signs 8 0x72a5a295a29175907293906395a25062a1326032a291926121303210a295a1b395a2)) = box5674_3_gram34_run8 := by decide +kernel

private def box5674_3_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram34_run8.bind (run row5674Orientation.signs 8 0x72a5a295a29175907293906395a25062a132))).map Grid.toRows)
private def box5674_3_gram34_run16 : Option (Grid 12) := box5674_3_gram34_run16Rows.map Grid.ofRows
private theorem box5674_3_gram34_run16_eq : (box5674_3_gram34_run8.bind (run row5674Orientation.signs 8 0x72a5a295a29175907293906395a25062a132)) = box5674_3_gram34_run16 := by decide +kernel

private def box5674_3_gram34_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram34_run16.bind (run row5674Orientation.signs 1 0x72a5))).map Grid.toRows)
private def box5674_3_gram34_run24 : Option (Grid 12) := box5674_3_gram34_run24Rows.map Grid.ofRows
private theorem box5674_3_gram34_run24_eq : (box5674_3_gram34_run16.bind (run row5674Orientation.signs 1 0x72a5)) = box5674_3_gram34_run24 := by decide +kernel

private theorem box5674_3_gram34_run : box5674_3_gram32_right.bind (run row5674Orientation.signs 25 0x72a5a295a29175907293906395a25062a1326032a291926121303210a295a1b395a2b162a13292612130a3973296b293a293) = box5674_3_gram34_run24 :=
  run_from_eq row5674Orientation.signs 8 17 0x72a5a295a29175907293906395a25062a1326032a291926121303210a295a1b395a2b162a13292612130a3973296b293a293 box5674_3_gram34_run0_eq (run_from_eq row5674Orientation.signs 8 9 0x72a5a295a29175907293906395a25062a1326032a291926121303210a295a1b395a2 box5674_3_gram34_run8_eq (run_from_eq row5674Orientation.signs 8 1 0x72a5a295a29175907293906395a25062a132 box5674_3_gram34_run16_eq (box5674_3_gram34_run24_eq)))

def box5674_3_gram34 : Tree 12 := .close 25 0x72a5a295a29175907293906395a25062a1326032a291926121303210a295a1b395a2b162a13292612130a3973296b293a293
private theorem box5674_3_gram34_checked : box5674_3_gram34.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram32_right = true :=
  Tree.checkToFrom_close_eq box5674_3_gram34_run (by decide +kernel)

def box5674_3_gram32 : Tree 12 := .split 1 0x9261 3 9 (-148601057991840) box5674_3_gram33 box5674_3_gram34
private theorem box5674_3_gram32_checked : box5674_3_gram32.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram30_right = true :=
  Tree.checkToFrom_split_eq box5674_3_gram32_run box5674_3_gram32_left_eq box5674_3_gram32_right_eq box5674_3_gram33_checked box5674_3_gram34_checked

def box5674_3_gram30 : Tree 12 := .split 29 0xa29595a2a29772a5a29595a2a29772a5a29595a2a29772a5a29595a2a29772a5a1b3b162a176b2637163a120a697a397a097b39676937293b932 1 9 (38941188872765) box5674_3_gram31 box5674_3_gram32
private theorem box5674_3_gram30_checked : box5674_3_gram30.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram24_right = true :=
  Tree.checkToFrom_split_eq box5674_3_gram30_run box5674_3_gram30_left_eq box5674_3_gram30_right_eq box5674_3_gram31_checked box5674_3_gram32_checked

def box5674_3_gram24 : Tree 12 := .split 17 0xb263b396b932b263b396b932b263b396a063b932a697a39782767693b29372939063 7 9 (-134601616162645) box5674_3_gram25 box5674_3_gram30
private theorem box5674_3_gram24_checked : box5674_3_gram24.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram20_right = true :=
  Tree.checkToFrom_split_eq box5674_3_gram24_run box5674_3_gram24_left_eq box5674_3_gram24_right_eq box5674_3_gram25_checked box5674_3_gram30_checked

def box5674_3_gram20 : Tree 12 := .split 1 0x9261 3 9 (-167489247583308) box5674_3_gram21 box5674_3_gram24
private theorem box5674_3_gram20_checked : box5674_3_gram20.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram19_left = true :=
  Tree.checkToFrom_split_eq box5674_3_gram20_run box5674_3_gram20_left_eq box5674_3_gram20_right_eq box5674_3_gram21_checked box5674_3_gram24_checked

private theorem box5674_3_gram35_run : box5674_3_gram19_right.bind (run row5674Orientation.signs 0 0x0) = box5674_3_gram19_right :=
  run_from_zero row5674Orientation.signs 0 box5674_3_gram19_right

private def box5674_3_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram19_right 0 0 3 9 (-158920169016973) false).map Grid.toRows)
private def box5674_3_gram35_left : Option (Grid 12) := box5674_3_gram35_leftRows.map Grid.ofRows
private theorem box5674_3_gram35_left_eq : splitChild? row5674Orientation.signs box5674_3_gram19_right 0 0 3 9 (-158920169016973) false = box5674_3_gram35_left := by decide +kernel

private def box5674_3_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram19_right 0 0 3 9 (-158920169016973) true).map Grid.toRows)
private def box5674_3_gram35_right : Option (Grid 12) := box5674_3_gram35_rightRows.map Grid.ofRows
private theorem box5674_3_gram35_right_eq : splitChild? row5674Orientation.signs box5674_3_gram19_right 0 0 3 9 (-158920169016973) true = box5674_3_gram35_right := by decide +kernel

private def box5674_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram35_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_3_gram36_run0 : Option (Grid 12) := box5674_3_gram36_run0Rows.map Grid.ofRows
private theorem box5674_3_gram36_run0_eq : (box5674_3_gram35_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_3_gram36_run0 := by decide +kernel

private theorem box5674_3_gram36_run : box5674_3_gram35_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_3_gram36_run0 :=
  box5674_3_gram36_run0_eq

def box5674_3_gram36 : Tree 12 := .close 1 0x9031
private theorem box5674_3_gram36_checked : box5674_3_gram36.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram35_left = true :=
  Tree.checkToFrom_close_eq box5674_3_gram36_run (by decide +kernel)

private def box5674_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram35_right.bind (run row5674Orientation.signs 4 0xb396b932b2939063))).map Grid.toRows)
private def box5674_3_gram37_run0 : Option (Grid 12) := box5674_3_gram37_run0Rows.map Grid.ofRows
private theorem box5674_3_gram37_run0_eq : (box5674_3_gram35_right.bind (run row5674Orientation.signs 4 0xb396b932b2939063)) = box5674_3_gram37_run0 := by decide +kernel

private theorem box5674_3_gram37_run : box5674_3_gram35_right.bind (run row5674Orientation.signs 4 0xb396b932b2939063) = box5674_3_gram37_run0 :=
  box5674_3_gram37_run0_eq

private def box5674_3_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram37_run0 0 0 7 9 (-134601616162645) false).map Grid.toRows)
private def box5674_3_gram37_left : Option (Grid 12) := box5674_3_gram37_leftRows.map Grid.ofRows
private theorem box5674_3_gram37_left_eq : splitChild? row5674Orientation.signs box5674_3_gram37_run0 0 0 7 9 (-134601616162645) false = box5674_3_gram37_left := by decide +kernel

private def box5674_3_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram37_run0 0 0 7 9 (-134601616162645) true).map Grid.toRows)
private def box5674_3_gram37_right : Option (Grid 12) := box5674_3_gram37_rightRows.map Grid.ofRows
private theorem box5674_3_gram37_right_eq : splitChild? row5674Orientation.signs box5674_3_gram37_run0 0 0 7 9 (-134601616162645) true = box5674_3_gram37_right := by decide +kernel

private def box5674_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram37_left.bind (run row5674Orientation.signs 8 0x312032bab2a5a2b3ba32a295a2b3b2a395a2ba52a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932a29595b3a2b3b2a3ba93a29353a9a397))).map Grid.toRows)
private def box5674_3_gram38_run0 : Option (Grid 12) := box5674_3_gram38_run0Rows.map Grid.ofRows
private theorem box5674_3_gram38_run0_eq : (box5674_3_gram37_left.bind (run row5674Orientation.signs 8 0x312032bab2a5a2b3ba32a295a2b3b2a395a2ba52a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932a29595b3a2b3b2a3ba93a29353a9a397)) = box5674_3_gram38_run0 := by decide +kernel

private def box5674_3_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram38_run0.bind (run row5674Orientation.signs 8 0x312032bab2a5a2b3ba32a295a2b3b2a395a2ba52a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932))).map Grid.toRows)
private def box5674_3_gram38_run8 : Option (Grid 12) := box5674_3_gram38_run8Rows.map Grid.ofRows
private theorem box5674_3_gram38_run8_eq : (box5674_3_gram38_run0.bind (run row5674Orientation.signs 8 0x312032bab2a5a2b3ba32a295a2b3b2a395a2ba52a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932)) = box5674_3_gram38_run8 := by decide +kernel

private def box5674_3_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram38_run8.bind (run row5674Orientation.signs 8 0x312032bab2a5a2b3ba32a295a2b3b2a395a2ba52a295a2b3b2a395a2))).map Grid.toRows)
private def box5674_3_gram38_run16 : Option (Grid 12) := box5674_3_gram38_run16Rows.map Grid.ofRows
private theorem box5674_3_gram38_run16_eq : (box5674_3_gram38_run8.bind (run row5674Orientation.signs 8 0x312032bab2a5a2b3ba32a295a2b3b2a395a2ba52a295a2b3b2a395a2)) = box5674_3_gram38_run16 := by decide +kernel

private def box5674_3_gram38_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram38_run16.bind (run row5674Orientation.signs 6 0x312032bab2a5a2b3ba32a295))).map Grid.toRows)
private def box5674_3_gram38_run24 : Option (Grid 12) := box5674_3_gram38_run24Rows.map Grid.ofRows
private theorem box5674_3_gram38_run24_eq : (box5674_3_gram38_run16.bind (run row5674Orientation.signs 6 0x312032bab2a5a2b3ba32a295)) = box5674_3_gram38_run24 := by decide +kernel

private theorem box5674_3_gram38_run : box5674_3_gram37_left.bind (run row5674Orientation.signs 30 0x312032bab2a5a2b3ba32a295a2b3b2a395a2ba52a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932a29595b3a2b3b2a3ba93a29353a9a397) = box5674_3_gram38_run24 :=
  run_from_eq row5674Orientation.signs 8 22 0x312032bab2a5a2b3ba32a295a2b3b2a395a2ba52a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932a29595b3a2b3b2a3ba93a29353a9a397 box5674_3_gram38_run0_eq (run_from_eq row5674Orientation.signs 8 14 0x312032bab2a5a2b3ba32a295a2b3b2a395a2ba52a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932 box5674_3_gram38_run8_eq (run_from_eq row5674Orientation.signs 8 6 0x312032bab2a5a2b3ba32a295a2b3b2a395a2ba52a295a2b3b2a395a2 box5674_3_gram38_run16_eq (box5674_3_gram38_run24_eq)))

def box5674_3_gram38 : Tree 12 := .close 30 0x312032bab2a5a2b3ba32a295a2b3b2a395a2ba52a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932a29595b3a2b3b2a3ba93a29353a9a397
private theorem box5674_3_gram38_checked : box5674_3_gram38.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram37_left = true :=
  Tree.checkToFrom_close_eq box5674_3_gram38_run (by decide +kernel)

private def box5674_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram37_right.bind (run row5674Orientation.signs 8 0x42909870b396a295804395a2b932439180419031a2b3a1b3b2a3ba93a293a193917371634091a397827676937293b162))).map Grid.toRows)
private def box5674_3_gram39_run0 : Option (Grid 12) := box5674_3_gram39_run0Rows.map Grid.ofRows
private theorem box5674_3_gram39_run0_eq : (box5674_3_gram37_right.bind (run row5674Orientation.signs 8 0x42909870b396a295804395a2b932439180419031a2b3a1b3b2a3ba93a293a193917371634091a397827676937293b162)) = box5674_3_gram39_run0 := by decide +kernel

private def box5674_3_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram39_run0.bind (run row5674Orientation.signs 8 0x42909870b396a295804395a2b932439180419031a2b3a1b3b2a3ba93a293a193))).map Grid.toRows)
private def box5674_3_gram39_run8 : Option (Grid 12) := box5674_3_gram39_run8Rows.map Grid.ofRows
private theorem box5674_3_gram39_run8_eq : (box5674_3_gram39_run0.bind (run row5674Orientation.signs 8 0x42909870b396a295804395a2b932439180419031a2b3a1b3b2a3ba93a293a193)) = box5674_3_gram39_run8 := by decide +kernel

private def box5674_3_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram39_run8.bind (run row5674Orientation.signs 8 0x42909870b396a295804395a2b9324391))).map Grid.toRows)
private def box5674_3_gram39_run16 : Option (Grid 12) := box5674_3_gram39_run16Rows.map Grid.ofRows
private theorem box5674_3_gram39_run16_eq : (box5674_3_gram39_run8.bind (run row5674Orientation.signs 8 0x42909870b396a295804395a2b9324391)) = box5674_3_gram39_run16 := by decide +kernel

private theorem box5674_3_gram39_run : box5674_3_gram37_right.bind (run row5674Orientation.signs 24 0x42909870b396a295804395a2b932439180419031a2b3a1b3b2a3ba93a293a193917371634091a397827676937293b162) = box5674_3_gram39_run16 :=
  run_from_eq row5674Orientation.signs 8 16 0x42909870b396a295804395a2b932439180419031a2b3a1b3b2a3ba93a293a193917371634091a397827676937293b162 box5674_3_gram39_run0_eq (run_from_eq row5674Orientation.signs 8 8 0x42909870b396a295804395a2b932439180419031a2b3a1b3b2a3ba93a293a193 box5674_3_gram39_run8_eq (box5674_3_gram39_run16_eq))

private def box5674_3_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram39_run16 0 0 1 9 (77683799704017) false).map Grid.toRows)
private def box5674_3_gram39_left : Option (Grid 12) := box5674_3_gram39_leftRows.map Grid.ofRows
private theorem box5674_3_gram39_left_eq : splitChild? row5674Orientation.signs box5674_3_gram39_run16 0 0 1 9 (77683799704017) false = box5674_3_gram39_left := by decide +kernel

private def box5674_3_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram39_run16 0 0 1 9 (77683799704017) true).map Grid.toRows)
private def box5674_3_gram39_right : Option (Grid 12) := box5674_3_gram39_rightRows.map Grid.ofRows
private theorem box5674_3_gram39_right_eq : splitChild? row5674Orientation.signs box5674_3_gram39_run16 0 0 1 9 (77683799704017) true = box5674_3_gram39_right := by decide +kernel

private def box5674_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram39_left.bind (run row5674Orientation.signs 8 0x312021b6b184b43040b3b031b396b184b162b062b932b291b430b396b184b062b932b291b430b396b1848192b062b932b2918291b430b396b1848192b062b932b432b29182919870b396b1848192b932b432829180419870b430b2a3ba9380438192b0624391a291429140919031))).map Grid.toRows)
private def box5674_3_gram40_run0 : Option (Grid 12) := box5674_3_gram40_run0Rows.map Grid.ofRows
private theorem box5674_3_gram40_run0_eq : (box5674_3_gram39_left.bind (run row5674Orientation.signs 8 0x312021b6b184b43040b3b031b396b184b162b062b932b291b430b396b184b062b932b291b430b396b1848192b062b932b2918291b430b396b1848192b062b932b432b29182919870b396b1848192b932b432829180419870b430b2a3ba9380438192b0624391a291429140919031)) = box5674_3_gram40_run0 := by decide +kernel

private def box5674_3_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram40_run0.bind (run row5674Orientation.signs 8 0x312021b6b184b43040b3b031b396b184b162b062b932b291b430b396b184b062b932b291b430b396b1848192b062b932b2918291b430b396b1848192b062b932b432b29182919870b396b1848192b932b432829180419870b430b2a3ba93))).map Grid.toRows)
private def box5674_3_gram40_run8 : Option (Grid 12) := box5674_3_gram40_run8Rows.map Grid.ofRows
private theorem box5674_3_gram40_run8_eq : (box5674_3_gram40_run0.bind (run row5674Orientation.signs 8 0x312021b6b184b43040b3b031b396b184b162b062b932b291b430b396b184b062b932b291b430b396b1848192b062b932b2918291b430b396b1848192b062b932b432b29182919870b396b1848192b932b432829180419870b430b2a3ba93)) = box5674_3_gram40_run8 := by decide +kernel

private def box5674_3_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram40_run8.bind (run row5674Orientation.signs 8 0x312021b6b184b43040b3b031b396b184b162b062b932b291b430b396b184b062b932b291b430b396b1848192b062b932b2918291b430b396b1848192b062b932b432b29182919870b396b1848192))).map Grid.toRows)
private def box5674_3_gram40_run16 : Option (Grid 12) := box5674_3_gram40_run16Rows.map Grid.ofRows
private theorem box5674_3_gram40_run16_eq : (box5674_3_gram40_run8.bind (run row5674Orientation.signs 8 0x312021b6b184b43040b3b031b396b184b162b062b932b291b430b396b184b062b932b291b430b396b1848192b062b932b2918291b430b396b1848192b062b932b432b29182919870b396b1848192)) = box5674_3_gram40_run16 := by decide +kernel

private def box5674_3_gram40_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram40_run16.bind (run row5674Orientation.signs 8 0x312021b6b184b43040b3b031b396b184b162b062b932b291b430b396b184b062b932b291b430b396b1848192b062b932b2918291b430b396b1848192b062))).map Grid.toRows)
private def box5674_3_gram40_run24 : Option (Grid 12) := box5674_3_gram40_run24Rows.map Grid.ofRows
private theorem box5674_3_gram40_run24_eq : (box5674_3_gram40_run16.bind (run row5674Orientation.signs 8 0x312021b6b184b43040b3b031b396b184b162b062b932b291b430b396b184b062b932b291b430b396b1848192b062b932b2918291b430b396b1848192b062)) = box5674_3_gram40_run24 := by decide +kernel

private def box5674_3_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram40_run24.bind (run row5674Orientation.signs 8 0x312021b6b184b43040b3b031b396b184b162b062b932b291b430b396b184b062b932b291b430b396b1848192b062))).map Grid.toRows)
private def box5674_3_gram40_run32 : Option (Grid 12) := box5674_3_gram40_run32Rows.map Grid.ofRows
private theorem box5674_3_gram40_run32_eq : (box5674_3_gram40_run24.bind (run row5674Orientation.signs 8 0x312021b6b184b43040b3b031b396b184b162b062b932b291b430b396b184b062b932b291b430b396b1848192b062)) = box5674_3_gram40_run32 := by decide +kernel

private def box5674_3_gram40_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram40_run32.bind (run row5674Orientation.signs 8 0x312021b6b184b43040b3b031b396b184b162b062b932b291b430b396b184))).map Grid.toRows)
private def box5674_3_gram40_run40 : Option (Grid 12) := box5674_3_gram40_run40Rows.map Grid.ofRows
private theorem box5674_3_gram40_run40_eq : (box5674_3_gram40_run32.bind (run row5674Orientation.signs 8 0x312021b6b184b43040b3b031b396b184b162b062b932b291b430b396b184)) = box5674_3_gram40_run40 := by decide +kernel

private def box5674_3_gram40_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram40_run40.bind (run row5674Orientation.signs 7 0x312021b6b184b43040b3b031b396))).map Grid.toRows)
private def box5674_3_gram40_run48 : Option (Grid 12) := box5674_3_gram40_run48Rows.map Grid.ofRows
private theorem box5674_3_gram40_run48_eq : (box5674_3_gram40_run40.bind (run row5674Orientation.signs 7 0x312021b6b184b43040b3b031b396)) = box5674_3_gram40_run48 := by decide +kernel

private theorem box5674_3_gram40_run : box5674_3_gram39_left.bind (run row5674Orientation.signs 55 0x312021b6b184b43040b3b031b396b184b162b062b932b291b430b396b184b062b932b291b430b396b1848192b062b932b2918291b430b396b1848192b062b932b432b29182919870b396b1848192b932b432829180419870b430b2a3ba9380438192b0624391a291429140919031) = box5674_3_gram40_run48 :=
  run_from_eq row5674Orientation.signs 8 47 0x312021b6b184b43040b3b031b396b184b162b062b932b291b430b396b184b062b932b291b430b396b1848192b062b932b2918291b430b396b1848192b062b932b432b29182919870b396b1848192b932b432829180419870b430b2a3ba9380438192b0624391a291429140919031 box5674_3_gram40_run0_eq (run_from_eq row5674Orientation.signs 8 39 0x312021b6b184b43040b3b031b396b184b162b062b932b291b430b396b184b062b932b291b430b396b1848192b062b932b2918291b430b396b1848192b062b932b432b29182919870b396b1848192b932b432829180419870b430b2a3ba93 box5674_3_gram40_run8_eq (run_from_eq row5674Orientation.signs 8 31 0x312021b6b184b43040b3b031b396b184b162b062b932b291b430b396b184b062b932b291b430b396b1848192b062b932b2918291b430b396b1848192b062b932b432b29182919870b396b1848192 box5674_3_gram40_run16_eq (run_from_eq row5674Orientation.signs 8 23 0x312021b6b184b43040b3b031b396b184b162b062b932b291b430b396b184b062b932b291b430b396b1848192b062b932b2918291b430b396b1848192b062 box5674_3_gram40_run24_eq (run_from_eq row5674Orientation.signs 8 15 0x312021b6b184b43040b3b031b396b184b162b062b932b291b430b396b184b062b932b291b430b396b1848192b062 box5674_3_gram40_run32_eq (run_from_eq row5674Orientation.signs 8 7 0x312021b6b184b43040b3b031b396b184b162b062b932b291b430b396b184 box5674_3_gram40_run40_eq (box5674_3_gram40_run48_eq))))))

def box5674_3_gram40 : Tree 12 := .close 55 0x312021b6b184b43040b3b031b396b184b162b062b932b291b430b396b184b062b932b291b430b396b1848192b062b932b2918291b430b396b1848192b062b932b432b29182919870b396b1848192b932b432829180419870b430b2a3ba9380438192b0624391a291429140919031
private theorem box5674_3_gram40_checked : box5674_3_gram40.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram39_left = true :=
  Tree.checkToFrom_close_eq box5674_3_gram40_run (by decide +kernel)

private def box5674_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram39_right.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_3_gram41_run0 : Option (Grid 12) := box5674_3_gram41_run0Rows.map Grid.ofRows
private theorem box5674_3_gram41_run0_eq : (box5674_3_gram39_right.bind (run row5674Orientation.signs 1 0x9031)) = box5674_3_gram41_run0 := by decide +kernel

private theorem box5674_3_gram41_run : box5674_3_gram39_right.bind (run row5674Orientation.signs 1 0x9031) = box5674_3_gram41_run0 :=
  box5674_3_gram41_run0_eq

def box5674_3_gram41 : Tree 12 := .close 1 0x9031
private theorem box5674_3_gram41_checked : box5674_3_gram41.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram39_right = true :=
  Tree.checkToFrom_close_eq box5674_3_gram41_run (by decide +kernel)

def box5674_3_gram39 : Tree 12 := .split 24 0x42909870b396a295804395a2b932439180419031a2b3a1b3b2a3ba93a293a193917371634091a397827676937293b162 1 9 (77683799704017) box5674_3_gram40 box5674_3_gram41
private theorem box5674_3_gram39_checked : box5674_3_gram39.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram37_right = true :=
  Tree.checkToFrom_split_eq box5674_3_gram39_run box5674_3_gram39_left_eq box5674_3_gram39_right_eq box5674_3_gram40_checked box5674_3_gram41_checked

def box5674_3_gram37 : Tree 12 := .split 4 0xb396b932b2939063 7 9 (-134601616162645) box5674_3_gram38 box5674_3_gram39
private theorem box5674_3_gram37_checked : box5674_3_gram37.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram35_right = true :=
  Tree.checkToFrom_split_eq box5674_3_gram37_run box5674_3_gram37_left_eq box5674_3_gram37_right_eq box5674_3_gram38_checked box5674_3_gram39_checked

def box5674_3_gram35 : Tree 12 := .split 0 0x0 3 9 (-158920169016973) box5674_3_gram36 box5674_3_gram37
private theorem box5674_3_gram35_checked : box5674_3_gram35.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram19_right = true :=
  Tree.checkToFrom_split_eq box5674_3_gram35_run box5674_3_gram35_left_eq box5674_3_gram35_right_eq box5674_3_gram36_checked box5674_3_gram37_checked

def box5674_3_gram19 : Tree 12 := .split 0 0x0 1 9 (61054112588889) box5674_3_gram20 box5674_3_gram35
private theorem box5674_3_gram19_checked : box5674_3_gram19.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box5674_3_gram19_run box5674_3_gram19_left_eq box5674_3_gram19_right_eq box5674_3_gram20_checked box5674_3_gram35_checked

def box5674_3_gram3 : Tree 12 := .split 0 0x0 7 9 (-158156286363845) box5674_3_gram4 box5674_3_gram19
private theorem box5674_3_gram3_checked : box5674_3_gram3.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box5674_3_gram3_run box5674_3_gram3_left_eq box5674_3_gram3_right_eq box5674_3_gram4_checked box5674_3_gram19_checked

private def box5674_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram2_right.bind (run row5674Orientation.signs 8 0x603293213210a295b93291322130321095b6b293b93293212130321021303210b2932130321021303296))).map Grid.toRows)
private def box5674_3_gram42_run0 : Option (Grid 12) := box5674_3_gram42_run0Rows.map Grid.ofRows
private theorem box5674_3_gram42_run0_eq : (box5674_3_gram2_right.bind (run row5674Orientation.signs 8 0x603293213210a295b93291322130321095b6b293b93293212130321021303210b2932130321021303296)) = box5674_3_gram42_run0 := by decide +kernel

private def box5674_3_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram42_run0.bind (run row5674Orientation.signs 8 0x603293213210a295b93291322130321095b6b293b93293212130))).map Grid.toRows)
private def box5674_3_gram42_run8 : Option (Grid 12) := box5674_3_gram42_run8Rows.map Grid.ofRows
private theorem box5674_3_gram42_run8_eq : (box5674_3_gram42_run0.bind (run row5674Orientation.signs 8 0x603293213210a295b93291322130321095b6b293b93293212130)) = box5674_3_gram42_run8 := by decide +kernel

private def box5674_3_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram42_run8.bind (run row5674Orientation.signs 5 0x603293213210a295b932))).map Grid.toRows)
private def box5674_3_gram42_run16 : Option (Grid 12) := box5674_3_gram42_run16Rows.map Grid.ofRows
private theorem box5674_3_gram42_run16_eq : (box5674_3_gram42_run8.bind (run row5674Orientation.signs 5 0x603293213210a295b932)) = box5674_3_gram42_run16 := by decide +kernel

private theorem box5674_3_gram42_run : box5674_3_gram2_right.bind (run row5674Orientation.signs 21 0x603293213210a295b93291322130321095b6b293b93293212130321021303210b2932130321021303296) = box5674_3_gram42_run16 :=
  run_from_eq row5674Orientation.signs 8 13 0x603293213210a295b93291322130321095b6b293b93293212130321021303210b2932130321021303296 box5674_3_gram42_run0_eq (run_from_eq row5674Orientation.signs 8 5 0x603293213210a295b93291322130321095b6b293b93293212130 box5674_3_gram42_run8_eq (box5674_3_gram42_run16_eq))

private def box5674_3_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram42_run16 0 0 7 9 (-158156286363845) false).map Grid.toRows)
private def box5674_3_gram42_left : Option (Grid 12) := box5674_3_gram42_leftRows.map Grid.ofRows
private theorem box5674_3_gram42_left_eq : splitChild? row5674Orientation.signs box5674_3_gram42_run16 0 0 7 9 (-158156286363845) false = box5674_3_gram42_left := by decide +kernel

private def box5674_3_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram42_run16 0 0 7 9 (-158156286363845) true).map Grid.toRows)
private def box5674_3_gram42_right : Option (Grid 12) := box5674_3_gram42_rightRows.map Grid.ofRows
private theorem box5674_3_gram42_right_eq : splitChild? row5674Orientation.signs box5674_3_gram42_run16 0 0 7 9 (-158156286363845) true = box5674_3_gram42_right := by decide +kernel

private def box5674_3_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram42_left.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3a3b2ba32a397b3a2ba5293a7a295a2b3b2a3a3b295a2ba52a295a2b3b2a3a3b295a2ba52a295a2b3b2a395a2ba52a295a2b3b2a3ba93a29395b898a7a397))).map Grid.toRows)
private def box5674_3_gram43_run0 : Option (Grid 12) := box5674_3_gram43_run0Rows.map Grid.ofRows
private theorem box5674_3_gram43_run0_eq : (box5674_3_gram42_left.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3a3b2ba32a397b3a2ba5293a7a295a2b3b2a3a3b295a2ba52a295a2b3b2a3a3b295a2ba52a295a2b3b2a395a2ba52a295a2b3b2a3ba93a29395b898a7a397)) = box5674_3_gram43_run0 := by decide +kernel

private def box5674_3_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram43_run0.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3a3b2ba32a397b3a2ba5293a7a295a2b3b2a3a3b295a2ba52a295a2b3b2a3a3b295a2ba52a295a2b3b2a395a2ba52))).map Grid.toRows)
private def box5674_3_gram43_run8 : Option (Grid 12) := box5674_3_gram43_run8Rows.map Grid.ofRows
private theorem box5674_3_gram43_run8_eq : (box5674_3_gram43_run0.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3a3b2ba32a397b3a2ba5293a7a295a2b3b2a3a3b295a2ba52a295a2b3b2a3a3b295a2ba52a295a2b3b2a395a2ba52)) = box5674_3_gram43_run8 := by decide +kernel

private def box5674_3_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram43_run8.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3a3b2ba32a397b3a2ba5293a7a295a2b3b2a3a3b295a2ba52a295a2b3b2a3))).map Grid.toRows)
private def box5674_3_gram43_run16 : Option (Grid 12) := box5674_3_gram43_run16Rows.map Grid.ofRows
private theorem box5674_3_gram43_run16_eq : (box5674_3_gram43_run8.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3a3b2ba32a397b3a2ba5293a7a295a2b3b2a3a3b295a2ba52a295a2b3b2a3)) = box5674_3_gram43_run16 := by decide +kernel

private def box5674_3_gram43_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram43_run16.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3a3b2ba32a397b3a2ba5293a7a295))).map Grid.toRows)
private def box5674_3_gram43_run24 : Option (Grid 12) := box5674_3_gram43_run24Rows.map Grid.ofRows
private theorem box5674_3_gram43_run24_eq : (box5674_3_gram43_run16.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3a3b2ba32a397b3a2ba5293a7a295)) = box5674_3_gram43_run24 := by decide +kernel

private def box5674_3_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram43_run24.bind (run row5674Orientation.signs 3 0x329692a5a2b3))).map Grid.toRows)
private def box5674_3_gram43_run32 : Option (Grid 12) := box5674_3_gram43_run32Rows.map Grid.ofRows
private theorem box5674_3_gram43_run32_eq : (box5674_3_gram43_run24.bind (run row5674Orientation.signs 3 0x329692a5a2b3)) = box5674_3_gram43_run32 := by decide +kernel

private theorem box5674_3_gram43_run : box5674_3_gram42_left.bind (run row5674Orientation.signs 35 0x329692a5a2b3b2a3a3b2ba32a397b3a2ba5293a7a295a2b3b2a3a3b295a2ba52a295a2b3b2a3a3b295a2ba52a295a2b3b2a395a2ba52a295a2b3b2a3ba93a29395b898a7a397) = box5674_3_gram43_run32 :=
  run_from_eq row5674Orientation.signs 8 27 0x329692a5a2b3b2a3a3b2ba32a397b3a2ba5293a7a295a2b3b2a3a3b295a2ba52a295a2b3b2a3a3b295a2ba52a295a2b3b2a395a2ba52a295a2b3b2a3ba93a29395b898a7a397 box5674_3_gram43_run0_eq (run_from_eq row5674Orientation.signs 8 19 0x329692a5a2b3b2a3a3b2ba32a397b3a2ba5293a7a295a2b3b2a3a3b295a2ba52a295a2b3b2a3a3b295a2ba52a295a2b3b2a395a2ba52 box5674_3_gram43_run8_eq (run_from_eq row5674Orientation.signs 8 11 0x329692a5a2b3b2a3a3b2ba32a397b3a2ba5293a7a295a2b3b2a3a3b295a2ba52a295a2b3b2a3 box5674_3_gram43_run16_eq (run_from_eq row5674Orientation.signs 8 3 0x329692a5a2b3b2a3a3b2ba32a397b3a2ba5293a7a295 box5674_3_gram43_run24_eq (box5674_3_gram43_run32_eq))))

def box5674_3_gram43 : Tree 12 := .close 35 0x329692a5a2b3b2a3a3b2ba32a397b3a2ba5293a7a295a2b3b2a3a3b295a2ba52a295a2b3b2a3a3b295a2ba52a295a2b3b2a395a2ba52a295a2b3b2a3ba93a29395b898a7a397
private theorem box5674_3_gram43_checked : box5674_3_gram43.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram42_left = true :=
  Tree.checkToFrom_close_eq box5674_3_gram43_run (by decide +kernel)

private def box5674_3_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram42_right.bind (run row5674Orientation.signs 1 0xa397))).map Grid.toRows)
private def box5674_3_gram44_run0 : Option (Grid 12) := box5674_3_gram44_run0Rows.map Grid.ofRows
private theorem box5674_3_gram44_run0_eq : (box5674_3_gram42_right.bind (run row5674Orientation.signs 1 0xa397)) = box5674_3_gram44_run0 := by decide +kernel

private theorem box5674_3_gram44_run : box5674_3_gram42_right.bind (run row5674Orientation.signs 1 0xa397) = box5674_3_gram44_run0 :=
  box5674_3_gram44_run0_eq

private def box5674_3_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram44_run0 0 0 1 9 (70821586329027) false).map Grid.toRows)
private def box5674_3_gram44_left : Option (Grid 12) := box5674_3_gram44_leftRows.map Grid.ofRows
private theorem box5674_3_gram44_left_eq : splitChild? row5674Orientation.signs box5674_3_gram44_run0 0 0 1 9 (70821586329027) false = box5674_3_gram44_left := by decide +kernel

private def box5674_3_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram44_run0 0 0 1 9 (70821586329027) true).map Grid.toRows)
private def box5674_3_gram44_right : Option (Grid 12) := box5674_3_gram44_rightRows.map Grid.ofRows
private theorem box5674_3_gram44_right_eq : splitChild? row5674Orientation.signs box5674_3_gram44_run0 0 0 1 9 (70821586329027) true = box5674_3_gram44_right := by decide +kernel

private def box5674_3_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram44_left.bind (run row5674Orientation.signs 8 0x312032bab2a5a295a2b3b2a3a3b295a2b3a2ba323210a295a2b3b2a3ba93a3b295a2b9322130b396a2b3ba93b293b93232919321))).map Grid.toRows)
private def box5674_3_gram45_run0 : Option (Grid 12) := box5674_3_gram45_run0Rows.map Grid.ofRows
private theorem box5674_3_gram45_run0_eq : (box5674_3_gram44_left.bind (run row5674Orientation.signs 8 0x312032bab2a5a295a2b3b2a3a3b295a2b3a2ba323210a295a2b3b2a3ba93a3b295a2b9322130b396a2b3ba93b293b93232919321)) = box5674_3_gram45_run0 := by decide +kernel

private def box5674_3_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram45_run0.bind (run row5674Orientation.signs 8 0x312032bab2a5a295a2b3b2a3a3b295a2b3a2ba323210a295a2b3b2a3ba93a3b295a2b932))).map Grid.toRows)
private def box5674_3_gram45_run8 : Option (Grid 12) := box5674_3_gram45_run8Rows.map Grid.ofRows
private theorem box5674_3_gram45_run8_eq : (box5674_3_gram45_run0.bind (run row5674Orientation.signs 8 0x312032bab2a5a295a2b3b2a3a3b295a2b3a2ba323210a295a2b3b2a3ba93a3b295a2b932)) = box5674_3_gram45_run8 := by decide +kernel

private def box5674_3_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram45_run8.bind (run row5674Orientation.signs 8 0x312032bab2a5a295a2b3b2a3a3b295a2b3a2ba32))).map Grid.toRows)
private def box5674_3_gram45_run16 : Option (Grid 12) := box5674_3_gram45_run16Rows.map Grid.ofRows
private theorem box5674_3_gram45_run16_eq : (box5674_3_gram45_run8.bind (run row5674Orientation.signs 8 0x312032bab2a5a295a2b3b2a3a3b295a2b3a2ba32)) = box5674_3_gram45_run16 := by decide +kernel

private def box5674_3_gram45_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram45_run16.bind (run row5674Orientation.signs 2 0x312032ba))).map Grid.toRows)
private def box5674_3_gram45_run24 : Option (Grid 12) := box5674_3_gram45_run24Rows.map Grid.ofRows
private theorem box5674_3_gram45_run24_eq : (box5674_3_gram45_run16.bind (run row5674Orientation.signs 2 0x312032ba)) = box5674_3_gram45_run24 := by decide +kernel

private theorem box5674_3_gram45_run : box5674_3_gram44_left.bind (run row5674Orientation.signs 26 0x312032bab2a5a295a2b3b2a3a3b295a2b3a2ba323210a295a2b3b2a3ba93a3b295a2b9322130b396a2b3ba93b293b93232919321) = box5674_3_gram45_run24 :=
  run_from_eq row5674Orientation.signs 8 18 0x312032bab2a5a295a2b3b2a3a3b295a2b3a2ba323210a295a2b3b2a3ba93a3b295a2b9322130b396a2b3ba93b293b93232919321 box5674_3_gram45_run0_eq (run_from_eq row5674Orientation.signs 8 10 0x312032bab2a5a295a2b3b2a3a3b295a2b3a2ba323210a295a2b3b2a3ba93a3b295a2b932 box5674_3_gram45_run8_eq (run_from_eq row5674Orientation.signs 8 2 0x312032bab2a5a295a2b3b2a3a3b295a2b3a2ba32 box5674_3_gram45_run16_eq (box5674_3_gram45_run24_eq)))

def box5674_3_gram45 : Tree 12 := .close 26 0x312032bab2a5a295a2b3b2a3a3b295a2b3a2ba323210a295a2b3b2a3ba93a3b295a2b9322130b396a2b3ba93b293b93232919321
private theorem box5674_3_gram45_checked : box5674_3_gram45.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram44_left = true :=
  Tree.checkToFrom_close_eq box5674_3_gram45_run (by decide +kernel)

private def box5674_3_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram44_right.bind (run row5674Orientation.signs 3 0xb06240919063))).map Grid.toRows)
private def box5674_3_gram46_run0 : Option (Grid 12) := box5674_3_gram46_run0Rows.map Grid.ofRows
private theorem box5674_3_gram46_run0_eq : (box5674_3_gram44_right.bind (run row5674Orientation.signs 3 0xb06240919063)) = box5674_3_gram46_run0 := by decide +kernel

private theorem box5674_3_gram46_run : box5674_3_gram44_right.bind (run row5674Orientation.signs 3 0xb06240919063) = box5674_3_gram46_run0 :=
  box5674_3_gram46_run0_eq

private def box5674_3_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram46_run0 0 0 3 9 (-99684703882810) false).map Grid.toRows)
private def box5674_3_gram46_left : Option (Grid 12) := box5674_3_gram46_leftRows.map Grid.ofRows
private theorem box5674_3_gram46_left_eq : splitChild? row5674Orientation.signs box5674_3_gram46_run0 0 0 3 9 (-99684703882810) false = box5674_3_gram46_left := by decide +kernel

private def box5674_3_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram46_run0 0 0 3 9 (-99684703882810) true).map Grid.toRows)
private def box5674_3_gram46_right : Option (Grid 12) := box5674_3_gram46_rightRows.map Grid.ofRows
private theorem box5674_3_gram46_right_eq : splitChild? row5674Orientation.signs box5674_3_gram46_run0 0 0 3 9 (-99684703882810) true = box5674_3_gram46_right := by decide +kernel

private def box5674_3_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram46_left.bind (run row5674Orientation.signs 8 0x62b1b2612130321021b6b194b932b470b2a3ba93b793b162b93240917490b396a2b3ba939063))).map Grid.toRows)
private def box5674_3_gram47_run0 : Option (Grid 12) := box5674_3_gram47_run0Rows.map Grid.ofRows
private theorem box5674_3_gram47_run0_eq : (box5674_3_gram46_left.bind (run row5674Orientation.signs 8 0x62b1b2612130321021b6b194b932b470b2a3ba93b793b162b93240917490b396a2b3ba939063)) = box5674_3_gram47_run0 := by decide +kernel

private def box5674_3_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram47_run0.bind (run row5674Orientation.signs 8 0x62b1b2612130321021b6b194b932b470b2a3ba93b793))).map Grid.toRows)
private def box5674_3_gram47_run8 : Option (Grid 12) := box5674_3_gram47_run8Rows.map Grid.ofRows
private theorem box5674_3_gram47_run8_eq : (box5674_3_gram47_run0.bind (run row5674Orientation.signs 8 0x62b1b2612130321021b6b194b932b470b2a3ba93b793)) = box5674_3_gram47_run8 := by decide +kernel

private def box5674_3_gram47_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram47_run8.bind (run row5674Orientation.signs 3 0x62b1b2612130))).map Grid.toRows)
private def box5674_3_gram47_run16 : Option (Grid 12) := box5674_3_gram47_run16Rows.map Grid.ofRows
private theorem box5674_3_gram47_run16_eq : (box5674_3_gram47_run8.bind (run row5674Orientation.signs 3 0x62b1b2612130)) = box5674_3_gram47_run16 := by decide +kernel

private theorem box5674_3_gram47_run : box5674_3_gram46_left.bind (run row5674Orientation.signs 19 0x62b1b2612130321021b6b194b932b470b2a3ba93b793b162b93240917490b396a2b3ba939063) = box5674_3_gram47_run16 :=
  run_from_eq row5674Orientation.signs 8 11 0x62b1b2612130321021b6b194b932b470b2a3ba93b793b162b93240917490b396a2b3ba939063 box5674_3_gram47_run0_eq (run_from_eq row5674Orientation.signs 8 3 0x62b1b2612130321021b6b194b932b470b2a3ba93b793 box5674_3_gram47_run8_eq (box5674_3_gram47_run16_eq))

def box5674_3_gram47 : Tree 12 := .close 19 0x62b1b2612130321021b6b194b932b470b2a3ba93b793b162b93240917490b396a2b3ba939063
private theorem box5674_3_gram47_checked : box5674_3_gram47.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram46_left = true :=
  Tree.checkToFrom_close_eq box5674_3_gram47_run (by decide +kernel)

private def box5674_3_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram46_right.bind (run row5674Orientation.signs 8 0xb194b162b932b470b7967693b2939263b932))).map Grid.toRows)
private def box5674_3_gram48_run0 : Option (Grid 12) := box5674_3_gram48_run0Rows.map Grid.ofRows
private theorem box5674_3_gram48_run0_eq : (box5674_3_gram46_right.bind (run row5674Orientation.signs 8 0xb194b162b932b470b7967693b2939263b932)) = box5674_3_gram48_run0 := by decide +kernel

private def box5674_3_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram48_run0.bind (run row5674Orientation.signs 1 0xb194))).map Grid.toRows)
private def box5674_3_gram48_run8 : Option (Grid 12) := box5674_3_gram48_run8Rows.map Grid.ofRows
private theorem box5674_3_gram48_run8_eq : (box5674_3_gram48_run0.bind (run row5674Orientation.signs 1 0xb194)) = box5674_3_gram48_run8 := by decide +kernel

private theorem box5674_3_gram48_run : box5674_3_gram46_right.bind (run row5674Orientation.signs 9 0xb194b162b932b470b7967693b2939263b932) = box5674_3_gram48_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0xb194b162b932b470b7967693b2939263b932 box5674_3_gram48_run0_eq (box5674_3_gram48_run8_eq)

def box5674_3_gram48 : Tree 12 := .close 9 0xb194b162b932b470b7967693b2939263b932
private theorem box5674_3_gram48_checked : box5674_3_gram48.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram46_right = true :=
  Tree.checkToFrom_close_eq box5674_3_gram48_run (by decide +kernel)

def box5674_3_gram46 : Tree 12 := .split 3 0xb06240919063 3 9 (-99684703882810) box5674_3_gram47 box5674_3_gram48
private theorem box5674_3_gram46_checked : box5674_3_gram46.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram44_right = true :=
  Tree.checkToFrom_split_eq box5674_3_gram46_run box5674_3_gram46_left_eq box5674_3_gram46_right_eq box5674_3_gram47_checked box5674_3_gram48_checked

def box5674_3_gram44 : Tree 12 := .split 1 0xa397 1 9 (70821586329027) box5674_3_gram45 box5674_3_gram46
private theorem box5674_3_gram44_checked : box5674_3_gram44.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram42_right = true :=
  Tree.checkToFrom_split_eq box5674_3_gram44_run box5674_3_gram44_left_eq box5674_3_gram44_right_eq box5674_3_gram45_checked box5674_3_gram46_checked

def box5674_3_gram42 : Tree 12 := .split 21 0x603293213210a295b93291322130321095b6b293b93293212130321021303210b2932130321021303296 7 9 (-158156286363845) box5674_3_gram43 box5674_3_gram44
private theorem box5674_3_gram42_checked : box5674_3_gram42.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box5674_3_gram42_run box5674_3_gram42_left_eq box5674_3_gram42_right_eq box5674_3_gram43_checked box5674_3_gram44_checked

def box5674_3_gram2 : Tree 12 := .split 0 0x0 3 9 (-129712868400371) box5674_3_gram3 box5674_3_gram42
theorem box5674_3_gram2_checked : box5674_3_gram2.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box5674_3_gram2_run box5674_3_gram2_left_eq box5674_3_gram2_right_eq box5674_3_gram3_checked box5674_3_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
