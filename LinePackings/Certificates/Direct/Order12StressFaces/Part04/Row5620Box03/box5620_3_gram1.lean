module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box03.Bounds

/-! # Gram checks for row 5620 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram0_left.bind (run row5620Orientation.signs 8 0x6032321021303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5620_3_gram1_run0 : Option (Grid 12) := box5620_3_gram1_run0Rows.map Grid.ofRows
private theorem box5620_3_gram1_run0_eq : (box5620_3_gram0_left.bind (run row5620Orientation.signs 8 0x6032321021303210326121303210326121303210326121303210)) = box5620_3_gram1_run0 := by decide +kernel

private def box5620_3_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram1_run0.bind (run row5620Orientation.signs 5 0x60323210213032103261))).map Grid.toRows)
private def box5620_3_gram1_run8 : Option (Grid 12) := box5620_3_gram1_run8Rows.map Grid.ofRows
private theorem box5620_3_gram1_run8_eq : (box5620_3_gram1_run0.bind (run row5620Orientation.signs 5 0x60323210213032103261)) = box5620_3_gram1_run8 := by decide +kernel

private theorem box5620_3_gram1_run : box5620_3_gram0_left.bind (run row5620Orientation.signs 13 0x6032321021303210326121303210326121303210326121303210) = box5620_3_gram1_run8 :=
  run_from_eq row5620Orientation.signs 8 5 0x6032321021303210326121303210326121303210326121303210 box5620_3_gram1_run0_eq (box5620_3_gram1_run8_eq)

private def box5620_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram1_run8 0 0 1 9 (105279960021136) false).map Grid.toRows)
private def box5620_3_gram1_left : Option (Grid 12) := box5620_3_gram1_leftRows.map Grid.ofRows
private theorem box5620_3_gram1_left_eq : splitChild? row5620Orientation.signs box5620_3_gram1_run8 0 0 1 9 (105279960021136) false = box5620_3_gram1_left := by decide +kernel

private def box5620_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram1_run8 0 0 1 9 (105279960021136) true).map Grid.toRows)
private def box5620_3_gram1_right : Option (Grid 12) := box5620_3_gram1_rightRows.map Grid.ofRows
private theorem box5620_3_gram1_right_eq : splitChild? row5620Orientation.signs box5620_3_gram1_run8 0 0 1 9 (105279960021136) true = box5620_3_gram1_right := by decide +kernel

private def box5620_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram1_left.bind (run row5620Orientation.signs 1 0x9321))).map Grid.toRows)
private def box5620_3_gram2_run0 : Option (Grid 12) := box5620_3_gram2_run0Rows.map Grid.ofRows
private theorem box5620_3_gram2_run0_eq : (box5620_3_gram1_left.bind (run row5620Orientation.signs 1 0x9321)) = box5620_3_gram2_run0 := by decide +kernel

private theorem box5620_3_gram2_run : box5620_3_gram1_left.bind (run row5620Orientation.signs 1 0x9321) = box5620_3_gram2_run0 :=
  box5620_3_gram2_run0_eq

private def box5620_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram2_run0 0 0 3 9 (-129712868400371) false).map Grid.toRows)
private def box5620_3_gram2_left : Option (Grid 12) := box5620_3_gram2_leftRows.map Grid.ofRows
private theorem box5620_3_gram2_left_eq : splitChild? row5620Orientation.signs box5620_3_gram2_run0 0 0 3 9 (-129712868400371) false = box5620_3_gram2_left := by decide +kernel

private def box5620_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram2_run0 0 0 3 9 (-129712868400371) true).map Grid.toRows)
private def box5620_3_gram2_right : Option (Grid 12) := box5620_3_gram2_rightRows.map Grid.ofRows
private theorem box5620_3_gram2_right_eq : splitChild? row5620Orientation.signs box5620_3_gram2_run0 0 0 3 9 (-129712868400371) true = box5620_3_gram2_right := by decide +kernel

private def box5620_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram2_left.bind (run row5620Orientation.signs 1 0x9843))).map Grid.toRows)
private def box5620_3_gram3_run0 : Option (Grid 12) := box5620_3_gram3_run0Rows.map Grid.ofRows
private theorem box5620_3_gram3_run0_eq : (box5620_3_gram2_left.bind (run row5620Orientation.signs 1 0x9843)) = box5620_3_gram3_run0 := by decide +kernel

private theorem box5620_3_gram3_run : box5620_3_gram2_left.bind (run row5620Orientation.signs 1 0x9843) = box5620_3_gram3_run0 :=
  box5620_3_gram3_run0_eq

private def box5620_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram3_run0 0 0 7 9 (-158156286363845) false).map Grid.toRows)
private def box5620_3_gram3_left : Option (Grid 12) := box5620_3_gram3_leftRows.map Grid.ofRows
private theorem box5620_3_gram3_left_eq : splitChild? row5620Orientation.signs box5620_3_gram3_run0 0 0 7 9 (-158156286363845) false = box5620_3_gram3_left := by decide +kernel

private def box5620_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram3_run0 0 0 7 9 (-158156286363845) true).map Grid.toRows)
private def box5620_3_gram3_right : Option (Grid 12) := box5620_3_gram3_rightRows.map Grid.ofRows
private theorem box5620_3_gram3_right_eq : splitChild? row5620Orientation.signs box5620_3_gram3_run0 0 0 7 9 (-158156286363845) true = box5620_3_gram3_right := by decide +kernel

private theorem box5620_3_gram4_run : box5620_3_gram3_left.bind (run row5620Orientation.signs 0 0x0) = box5620_3_gram3_left :=
  run_from_zero row5620Orientation.signs 0 box5620_3_gram3_left

private def box5620_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram3_left 0 0 1 9 (61054112588889) false).map Grid.toRows)
private def box5620_3_gram4_left : Option (Grid 12) := box5620_3_gram4_leftRows.map Grid.ofRows
private theorem box5620_3_gram4_left_eq : splitChild? row5620Orientation.signs box5620_3_gram3_left 0 0 1 9 (61054112588889) false = box5620_3_gram4_left := by decide +kernel

private def box5620_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram3_left 0 0 1 9 (61054112588889) true).map Grid.toRows)
private def box5620_3_gram4_right : Option (Grid 12) := box5620_3_gram4_rightRows.map Grid.ofRows
private theorem box5620_3_gram4_right_eq : splitChild? row5620Orientation.signs box5620_3_gram3_left 0 0 1 9 (61054112588889) true = box5620_3_gram4_right := by decide +kernel

private theorem box5620_3_gram5_run : box5620_3_gram4_left.bind (run row5620Orientation.signs 0 0x0) = box5620_3_gram4_left :=
  run_from_zero row5620Orientation.signs 0 box5620_3_gram4_left

private def box5620_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram4_left 0 0 3 9 (-167489247583308) false).map Grid.toRows)
private def box5620_3_gram5_left : Option (Grid 12) := box5620_3_gram5_leftRows.map Grid.ofRows
private theorem box5620_3_gram5_left_eq : splitChild? row5620Orientation.signs box5620_3_gram4_left 0 0 3 9 (-167489247583308) false = box5620_3_gram5_left := by decide +kernel

private def box5620_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram4_left 0 0 3 9 (-167489247583308) true).map Grid.toRows)
private def box5620_3_gram5_right : Option (Grid 12) := box5620_3_gram5_rightRows.map Grid.ofRows
private theorem box5620_3_gram5_right_eq : splitChild? row5620Orientation.signs box5620_3_gram4_left 0 0 3 9 (-167489247583308) true = box5620_3_gram5_right := by decide +kernel

private def box5620_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram5_left.bind (run row5620Orientation.signs 3 0x726376939063))).map Grid.toRows)
private def box5620_3_gram6_run0 : Option (Grid 12) := box5620_3_gram6_run0Rows.map Grid.ofRows
private theorem box5620_3_gram6_run0_eq : (box5620_3_gram5_left.bind (run row5620Orientation.signs 3 0x726376939063)) = box5620_3_gram6_run0 := by decide +kernel

private theorem box5620_3_gram6_run : box5620_3_gram5_left.bind (run row5620Orientation.signs 3 0x726376939063) = box5620_3_gram6_run0 :=
  box5620_3_gram6_run0_eq

private def box5620_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram6_run0 0 0 7 9 (-181710956565045) false).map Grid.toRows)
private def box5620_3_gram6_left : Option (Grid 12) := box5620_3_gram6_leftRows.map Grid.ofRows
private theorem box5620_3_gram6_left_eq : splitChild? row5620Orientation.signs box5620_3_gram6_run0 0 0 7 9 (-181710956565045) false = box5620_3_gram6_left := by decide +kernel

private def box5620_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram6_run0 0 0 7 9 (-181710956565045) true).map Grid.toRows)
private def box5620_3_gram6_right : Option (Grid 12) := box5620_3_gram6_rightRows.map Grid.ofRows
private theorem box5620_3_gram6_right_eq : splitChild? row5620Orientation.signs box5620_3_gram6_run0 0 0 7 9 (-181710956565045) true = box5620_3_gram6_right := by decide +kernel

private def box5620_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram6_left.bind (run row5620Orientation.signs 3 0xa063a697a397))).map Grid.toRows)
private def box5620_3_gram7_run0 : Option (Grid 12) := box5620_3_gram7_run0Rows.map Grid.ofRows
private theorem box5620_3_gram7_run0_eq : (box5620_3_gram6_left.bind (run row5620Orientation.signs 3 0xa063a697a397)) = box5620_3_gram7_run0 := by decide +kernel

private theorem box5620_3_gram7_run : box5620_3_gram6_left.bind (run row5620Orientation.signs 3 0xa063a697a397) = box5620_3_gram7_run0 :=
  box5620_3_gram7_run0_eq

private def box5620_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram7_run0 0 0 1 9 (38941188872765) false).map Grid.toRows)
private def box5620_3_gram7_left : Option (Grid 12) := box5620_3_gram7_leftRows.map Grid.ofRows
private theorem box5620_3_gram7_left_eq : splitChild? row5620Orientation.signs box5620_3_gram7_run0 0 0 1 9 (38941188872765) false = box5620_3_gram7_left := by decide +kernel

private def box5620_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram7_run0 0 0 1 9 (38941188872765) true).map Grid.toRows)
private def box5620_3_gram7_right : Option (Grid 12) := box5620_3_gram7_rightRows.map Grid.ofRows
private theorem box5620_3_gram7_right_eq : splitChild? row5620Orientation.signs box5620_3_gram7_run0 0 0 1 9 (38941188872765) true = box5620_3_gram7_right := by decide +kernel

private def box5620_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram7_left.bind (run row5620Orientation.signs 8 0x7162713272902190927072a990a7a097a09292619031))).map Grid.toRows)
private def box5620_3_gram8_run0 : Option (Grid 12) := box5620_3_gram8_run0Rows.map Grid.ofRows
private theorem box5620_3_gram8_run0_eq : (box5620_3_gram7_left.bind (run row5620Orientation.signs 8 0x7162713272902190927072a990a7a097a09292619031)) = box5620_3_gram8_run0 := by decide +kernel

private def box5620_3_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram8_run0.bind (run row5620Orientation.signs 3 0x716271327290))).map Grid.toRows)
private def box5620_3_gram8_run8 : Option (Grid 12) := box5620_3_gram8_run8Rows.map Grid.ofRows
private theorem box5620_3_gram8_run8_eq : (box5620_3_gram8_run0.bind (run row5620Orientation.signs 3 0x716271327290)) = box5620_3_gram8_run8 := by decide +kernel

private theorem box5620_3_gram8_run : box5620_3_gram7_left.bind (run row5620Orientation.signs 11 0x7162713272902190927072a990a7a097a09292619031) = box5620_3_gram8_run8 :=
  run_from_eq row5620Orientation.signs 8 3 0x7162713272902190927072a990a7a097a09292619031 box5620_3_gram8_run0_eq (box5620_3_gram8_run8_eq)

def box5620_3_gram8 : Tree 12 := .close 11 0x7162713272902190927072a990a7a097a09292619031
private theorem box5620_3_gram8_checked : box5620_3_gram8.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box5620_3_gram8_run (by decide +kernel)

private def box5620_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram7_right.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_3_gram9_run0 : Option (Grid 12) := box5620_3_gram9_run0Rows.map Grid.ofRows
private theorem box5620_3_gram9_run0_eq : (box5620_3_gram7_right.bind (run row5620Orientation.signs 1 0x9031)) = box5620_3_gram9_run0 := by decide +kernel

private theorem box5620_3_gram9_run : box5620_3_gram7_right.bind (run row5620Orientation.signs 1 0x9031) = box5620_3_gram9_run0 :=
  box5620_3_gram9_run0_eq

def box5620_3_gram9 : Tree 12 := .close 1 0x9031
private theorem box5620_3_gram9_checked : box5620_3_gram9.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box5620_3_gram9_run (by decide +kernel)

def box5620_3_gram7 : Tree 12 := .split 3 0xa063a697a397 1 9 (38941188872765) box5620_3_gram8 box5620_3_gram9
private theorem box5620_3_gram7_checked : box5620_3_gram7.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram6_left = true :=
  Tree.checkToFrom_split_eq box5620_3_gram7_run box5620_3_gram7_left_eq box5620_3_gram7_right_eq box5620_3_gram8_checked box5620_3_gram9_checked

private def box5620_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram6_right.bind (run row5620Orientation.signs 4 0xa063a697a3977693))).map Grid.toRows)
private def box5620_3_gram10_run0 : Option (Grid 12) := box5620_3_gram10_run0Rows.map Grid.ofRows
private theorem box5620_3_gram10_run0_eq : (box5620_3_gram6_right.bind (run row5620Orientation.signs 4 0xa063a697a3977693)) = box5620_3_gram10_run0 := by decide +kernel

private theorem box5620_3_gram10_run : box5620_3_gram6_right.bind (run row5620Orientation.signs 4 0xa063a697a3977693) = box5620_3_gram10_run0 :=
  box5620_3_gram10_run0_eq

private def box5620_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram10_run0 0 0 1 9 (38941188872765) false).map Grid.toRows)
private def box5620_3_gram10_left : Option (Grid 12) := box5620_3_gram10_leftRows.map Grid.ofRows
private theorem box5620_3_gram10_left_eq : splitChild? row5620Orientation.signs box5620_3_gram10_run0 0 0 1 9 (38941188872765) false = box5620_3_gram10_left := by decide +kernel

private def box5620_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram10_run0 0 0 1 9 (38941188872765) true).map Grid.toRows)
private def box5620_3_gram10_right : Option (Grid 12) := box5620_3_gram10_rightRows.map Grid.ofRows
private theorem box5620_3_gram10_right_eq : splitChild? row5620Orientation.signs box5620_3_gram10_run0 0 0 1 9 (38941188872765) true = box5620_3_gram10_right := by decide +kernel

private def box5620_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram10_left.bind (run row5620Orientation.signs 8 0x609290726072927072a990a7a295729395a2a09292619031))).map Grid.toRows)
private def box5620_3_gram11_run0 : Option (Grid 12) := box5620_3_gram11_run0Rows.map Grid.ofRows
private theorem box5620_3_gram11_run0_eq : (box5620_3_gram10_left.bind (run row5620Orientation.signs 8 0x609290726072927072a990a7a295729395a2a09292619031)) = box5620_3_gram11_run0 := by decide +kernel

private def box5620_3_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram11_run0.bind (run row5620Orientation.signs 4 0x6092907260729270))).map Grid.toRows)
private def box5620_3_gram11_run8 : Option (Grid 12) := box5620_3_gram11_run8Rows.map Grid.ofRows
private theorem box5620_3_gram11_run8_eq : (box5620_3_gram11_run0.bind (run row5620Orientation.signs 4 0x6092907260729270)) = box5620_3_gram11_run8 := by decide +kernel

private theorem box5620_3_gram11_run : box5620_3_gram10_left.bind (run row5620Orientation.signs 12 0x609290726072927072a990a7a295729395a2a09292619031) = box5620_3_gram11_run8 :=
  run_from_eq row5620Orientation.signs 8 4 0x609290726072927072a990a7a295729395a2a09292619031 box5620_3_gram11_run0_eq (box5620_3_gram11_run8_eq)

def box5620_3_gram11 : Tree 12 := .close 12 0x609290726072927072a990a7a295729395a2a09292619031
private theorem box5620_3_gram11_checked : box5620_3_gram11.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box5620_3_gram11_run (by decide +kernel)

private def box5620_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram10_right.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_3_gram12_run0 : Option (Grid 12) := box5620_3_gram12_run0Rows.map Grid.ofRows
private theorem box5620_3_gram12_run0_eq : (box5620_3_gram10_right.bind (run row5620Orientation.signs 1 0x9031)) = box5620_3_gram12_run0 := by decide +kernel

private theorem box5620_3_gram12_run : box5620_3_gram10_right.bind (run row5620Orientation.signs 1 0x9031) = box5620_3_gram12_run0 :=
  box5620_3_gram12_run0_eq

def box5620_3_gram12 : Tree 12 := .close 1 0x9031
private theorem box5620_3_gram12_checked : box5620_3_gram12.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box5620_3_gram12_run (by decide +kernel)

def box5620_3_gram10 : Tree 12 := .split 4 0xa063a697a3977693 1 9 (38941188872765) box5620_3_gram11 box5620_3_gram12
private theorem box5620_3_gram10_checked : box5620_3_gram10.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box5620_3_gram10_run box5620_3_gram10_left_eq box5620_3_gram10_right_eq box5620_3_gram11_checked box5620_3_gram12_checked

def box5620_3_gram6 : Tree 12 := .split 3 0x726376939063 7 9 (-181710956565045) box5620_3_gram7 box5620_3_gram10
private theorem box5620_3_gram6_checked : box5620_3_gram6.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram5_left = true :=
  Tree.checkToFrom_split_eq box5620_3_gram6_run box5620_3_gram6_left_eq box5620_3_gram6_right_eq box5620_3_gram7_checked box5620_3_gram10_checked

private def box5620_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram5_right.bind (run row5620Orientation.signs 4 0x7263769382939063))).map Grid.toRows)
private def box5620_3_gram13_run0 : Option (Grid 12) := box5620_3_gram13_run0Rows.map Grid.ofRows
private theorem box5620_3_gram13_run0_eq : (box5620_3_gram5_right.bind (run row5620Orientation.signs 4 0x7263769382939063)) = box5620_3_gram13_run0 := by decide +kernel

private theorem box5620_3_gram13_run : box5620_3_gram5_right.bind (run row5620Orientation.signs 4 0x7263769382939063) = box5620_3_gram13_run0 :=
  box5620_3_gram13_run0_eq

private def box5620_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram13_run0 0 0 7 9 (-181710956565045) false).map Grid.toRows)
private def box5620_3_gram13_left : Option (Grid 12) := box5620_3_gram13_leftRows.map Grid.ofRows
private theorem box5620_3_gram13_left_eq : splitChild? row5620Orientation.signs box5620_3_gram13_run0 0 0 7 9 (-181710956565045) false = box5620_3_gram13_left := by decide +kernel

private def box5620_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram13_run0 0 0 7 9 (-181710956565045) true).map Grid.toRows)
private def box5620_3_gram13_right : Option (Grid 12) := box5620_3_gram13_rightRows.map Grid.ofRows
private theorem box5620_3_gram13_right_eq : splitChild? row5620Orientation.signs box5620_3_gram13_run0 0 0 7 9 (-181710956565045) true = box5620_3_gram13_right := by decide +kernel

private def box5620_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram13_left.bind (run row5620Orientation.signs 2 0xa3979832))).map Grid.toRows)
private def box5620_3_gram14_run0 : Option (Grid 12) := box5620_3_gram14_run0Rows.map Grid.ofRows
private theorem box5620_3_gram14_run0_eq : (box5620_3_gram13_left.bind (run row5620Orientation.signs 2 0xa3979832)) = box5620_3_gram14_run0 := by decide +kernel

private theorem box5620_3_gram14_run : box5620_3_gram13_left.bind (run row5620Orientation.signs 2 0xa3979832) = box5620_3_gram14_run0 :=
  box5620_3_gram14_run0_eq

private def box5620_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram14_run0 0 0 1 9 (38941188872765) false).map Grid.toRows)
private def box5620_3_gram14_left : Option (Grid 12) := box5620_3_gram14_leftRows.map Grid.ofRows
private theorem box5620_3_gram14_left_eq : splitChild? row5620Orientation.signs box5620_3_gram14_run0 0 0 1 9 (38941188872765) false = box5620_3_gram14_left := by decide +kernel

private def box5620_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram14_run0 0 0 1 9 (38941188872765) true).map Grid.toRows)
private def box5620_3_gram14_right : Option (Grid 12) := box5620_3_gram14_rightRows.map Grid.ofRows
private theorem box5620_3_gram14_right_eq : splitChild? row5620Orientation.signs box5620_3_gram14_run0 0 0 1 9 (38941188872765) true = box5620_3_gram14_right := by decide +kernel

private def box5620_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram14_left.bind (run row5620Orientation.signs 7 0x91727132213072a932a972939261))).map Grid.toRows)
private def box5620_3_gram15_run0 : Option (Grid 12) := box5620_3_gram15_run0Rows.map Grid.ofRows
private theorem box5620_3_gram15_run0_eq : (box5620_3_gram14_left.bind (run row5620Orientation.signs 7 0x91727132213072a932a972939261)) = box5620_3_gram15_run0 := by decide +kernel

private theorem box5620_3_gram15_run : box5620_3_gram14_left.bind (run row5620Orientation.signs 7 0x91727132213072a932a972939261) = box5620_3_gram15_run0 :=
  box5620_3_gram15_run0_eq

def box5620_3_gram15 : Tree 12 := .close 7 0x91727132213072a932a972939261
private theorem box5620_3_gram15_checked : box5620_3_gram15.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram14_left = true :=
  Tree.checkToFrom_close_eq box5620_3_gram15_run (by decide +kernel)

private def box5620_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram14_right.bind (run row5620Orientation.signs 8 0x83969286a2958194a29395a281629832829198419286a2958194a29381629832829198419286819495a28162983282919841928681948162983282919841429092868194a29381629832829198419286819481629832829198418194816298328291984181948162983282919841819481629832829198418162829198418194816298328291819440919261))).map Grid.toRows)
private def box5620_3_gram16_run0 : Option (Grid 12) := box5620_3_gram16_run0Rows.map Grid.ofRows
private theorem box5620_3_gram16_run0_eq : (box5620_3_gram14_right.bind (run row5620Orientation.signs 8 0x83969286a2958194a29395a281629832829198419286a2958194a29381629832829198419286819495a28162983282919841928681948162983282919841429092868194a29381629832829198419286819481629832829198418194816298328291984181948162983282919841819481629832829198418162829198418194816298328291819440919261)) = box5620_3_gram16_run0 := by decide +kernel

private def box5620_3_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram16_run0.bind (run row5620Orientation.signs 8 0x83969286a2958194a29395a281629832829198419286a2958194a29381629832829198419286819495a28162983282919841928681948162983282919841429092868194a293816298328291984192868194816298328291984181948162983282919841819481629832829198418194816298328291984181628291))).map Grid.toRows)
private def box5620_3_gram16_run8 : Option (Grid 12) := box5620_3_gram16_run8Rows.map Grid.ofRows
private theorem box5620_3_gram16_run8_eq : (box5620_3_gram16_run0.bind (run row5620Orientation.signs 8 0x83969286a2958194a29395a281629832829198419286a2958194a29381629832829198419286819495a28162983282919841928681948162983282919841429092868194a293816298328291984192868194816298328291984181948162983282919841819481629832829198418194816298328291984181628291)) = box5620_3_gram16_run8 := by decide +kernel

private def box5620_3_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram16_run8.bind (run row5620Orientation.signs 8 0x83969286a2958194a29395a281629832829198419286a2958194a29381629832829198419286819495a28162983282919841928681948162983282919841429092868194a2938162983282919841928681948162983282919841819481629832829198418194816298328291))).map Grid.toRows)
private def box5620_3_gram16_run16 : Option (Grid 12) := box5620_3_gram16_run16Rows.map Grid.ofRows
private theorem box5620_3_gram16_run16_eq : (box5620_3_gram16_run8.bind (run row5620Orientation.signs 8 0x83969286a2958194a29395a281629832829198419286a2958194a29381629832829198419286819495a28162983282919841928681948162983282919841429092868194a2938162983282919841928681948162983282919841819481629832829198418194816298328291)) = box5620_3_gram16_run16 := by decide +kernel

private def box5620_3_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram16_run16.bind (run row5620Orientation.signs 8 0x83969286a2958194a29395a281629832829198419286a2958194a29381629832829198419286819495a28162983282919841928681948162983282919841429092868194a29381629832829198419286819481629832829198418194))).map Grid.toRows)
private def box5620_3_gram16_run24 : Option (Grid 12) := box5620_3_gram16_run24Rows.map Grid.ofRows
private theorem box5620_3_gram16_run24_eq : (box5620_3_gram16_run16.bind (run row5620Orientation.signs 8 0x83969286a2958194a29395a281629832829198419286a2958194a29381629832829198419286819495a28162983282919841928681948162983282919841429092868194a29381629832829198419286819481629832829198418194)) = box5620_3_gram16_run24 := by decide +kernel

private def box5620_3_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram16_run24.bind (run row5620Orientation.signs 8 0x83969286a2958194a29395a281629832829198419286a2958194a29381629832829198419286819495a28162983282919841928681948162983282919841429092868194a293816298328291))).map Grid.toRows)
private def box5620_3_gram16_run32 : Option (Grid 12) := box5620_3_gram16_run32Rows.map Grid.ofRows
private theorem box5620_3_gram16_run32_eq : (box5620_3_gram16_run24.bind (run row5620Orientation.signs 8 0x83969286a2958194a29395a281629832829198419286a2958194a29381629832829198419286819495a28162983282919841928681948162983282919841429092868194a293816298328291)) = box5620_3_gram16_run32 := by decide +kernel

private def box5620_3_gram16_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram16_run32.bind (run row5620Orientation.signs 8 0x83969286a2958194a29395a281629832829198419286a2958194a29381629832829198419286819495a2816298328291984192868194816298328291))).map Grid.toRows)
private def box5620_3_gram16_run40 : Option (Grid 12) := box5620_3_gram16_run40Rows.map Grid.ofRows
private theorem box5620_3_gram16_run40_eq : (box5620_3_gram16_run32.bind (run row5620Orientation.signs 8 0x83969286a2958194a29395a281629832829198419286a2958194a29381629832829198419286819495a2816298328291984192868194816298328291)) = box5620_3_gram16_run40 := by decide +kernel

private def box5620_3_gram16_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram16_run40.bind (run row5620Orientation.signs 8 0x83969286a2958194a29395a281629832829198419286a2958194a29381629832829198419286819495a28162))).map Grid.toRows)
private def box5620_3_gram16_run48 : Option (Grid 12) := box5620_3_gram16_run48Rows.map Grid.ofRows
private theorem box5620_3_gram16_run48_eq : (box5620_3_gram16_run40.bind (run row5620Orientation.signs 8 0x83969286a2958194a29395a281629832829198419286a2958194a29381629832829198419286819495a28162)) = box5620_3_gram16_run48 := by decide +kernel

private def box5620_3_gram16_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram16_run48.bind (run row5620Orientation.signs 8 0x83969286a2958194a29395a281629832829198419286a2958194a293))).map Grid.toRows)
private def box5620_3_gram16_run56 : Option (Grid 12) := box5620_3_gram16_run56Rows.map Grid.ofRows
private theorem box5620_3_gram16_run56_eq : (box5620_3_gram16_run48.bind (run row5620Orientation.signs 8 0x83969286a2958194a29395a281629832829198419286a2958194a293)) = box5620_3_gram16_run56 := by decide +kernel

private def box5620_3_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram16_run56.bind (run row5620Orientation.signs 6 0x83969286a2958194a29395a2))).map Grid.toRows)
private def box5620_3_gram16_run64 : Option (Grid 12) := box5620_3_gram16_run64Rows.map Grid.ofRows
private theorem box5620_3_gram16_run64_eq : (box5620_3_gram16_run56.bind (run row5620Orientation.signs 6 0x83969286a2958194a29395a2)) = box5620_3_gram16_run64 := by decide +kernel

private theorem box5620_3_gram16_run : box5620_3_gram14_right.bind (run row5620Orientation.signs 70 0x83969286a2958194a29395a281629832829198419286a2958194a29381629832829198419286819495a28162983282919841928681948162983282919841429092868194a29381629832829198419286819481629832829198418194816298328291984181948162983282919841819481629832829198418162829198418194816298328291819440919261) = box5620_3_gram16_run64 :=
  run_from_eq row5620Orientation.signs 8 62 0x83969286a2958194a29395a281629832829198419286a2958194a29381629832829198419286819495a28162983282919841928681948162983282919841429092868194a29381629832829198419286819481629832829198418194816298328291984181948162983282919841819481629832829198418162829198418194816298328291819440919261 box5620_3_gram16_run0_eq (run_from_eq row5620Orientation.signs 8 54 0x83969286a2958194a29395a281629832829198419286a2958194a29381629832829198419286819495a28162983282919841928681948162983282919841429092868194a293816298328291984192868194816298328291984181948162983282919841819481629832829198418194816298328291984181628291 box5620_3_gram16_run8_eq (run_from_eq row5620Orientation.signs 8 46 0x83969286a2958194a29395a281629832829198419286a2958194a29381629832829198419286819495a28162983282919841928681948162983282919841429092868194a2938162983282919841928681948162983282919841819481629832829198418194816298328291 box5620_3_gram16_run16_eq (run_from_eq row5620Orientation.signs 8 38 0x83969286a2958194a29395a281629832829198419286a2958194a29381629832829198419286819495a28162983282919841928681948162983282919841429092868194a29381629832829198419286819481629832829198418194 box5620_3_gram16_run24_eq (run_from_eq row5620Orientation.signs 8 30 0x83969286a2958194a29395a281629832829198419286a2958194a29381629832829198419286819495a28162983282919841928681948162983282919841429092868194a293816298328291 box5620_3_gram16_run32_eq (run_from_eq row5620Orientation.signs 8 22 0x83969286a2958194a29395a281629832829198419286a2958194a29381629832829198419286819495a2816298328291984192868194816298328291 box5620_3_gram16_run40_eq (run_from_eq row5620Orientation.signs 8 14 0x83969286a2958194a29395a281629832829198419286a2958194a29381629832829198419286819495a28162 box5620_3_gram16_run48_eq (run_from_eq row5620Orientation.signs 8 6 0x83969286a2958194a29395a281629832829198419286a2958194a293 box5620_3_gram16_run56_eq (box5620_3_gram16_run64_eq))))))))

private def box5620_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram16_run64 0 0 3 9 (-148601057991840) false).map Grid.toRows)
private def box5620_3_gram16_left : Option (Grid 12) := box5620_3_gram16_leftRows.map Grid.ofRows
private theorem box5620_3_gram16_left_eq : splitChild? row5620Orientation.signs box5620_3_gram16_run64 0 0 3 9 (-148601057991840) false = box5620_3_gram16_left := by decide +kernel

private def box5620_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram16_run64 0 0 3 9 (-148601057991840) true).map Grid.toRows)
private def box5620_3_gram16_right : Option (Grid 12) := box5620_3_gram16_rightRows.map Grid.ofRows
private theorem box5620_3_gram16_right_eq : splitChild? row5620Orientation.signs box5620_3_gram16_run64 0 0 3 9 (-148601057991840) true = box5620_3_gram16_right := by decide +kernel

private def box5620_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram16_left.bind (run row5620Orientation.signs 4 0x937272a992869843))).map Grid.toRows)
private def box5620_3_gram17_run0 : Option (Grid 12) := box5620_3_gram17_run0Rows.map Grid.ofRows
private theorem box5620_3_gram17_run0_eq : (box5620_3_gram16_left.bind (run row5620Orientation.signs 4 0x937272a992869843)) = box5620_3_gram17_run0 := by decide +kernel

private theorem box5620_3_gram17_run : box5620_3_gram16_left.bind (run row5620Orientation.signs 4 0x937272a992869843) = box5620_3_gram17_run0 :=
  box5620_3_gram17_run0_eq

def box5620_3_gram17 : Tree 12 := .close 4 0x937272a992869843
private theorem box5620_3_gram17_checked : box5620_3_gram17.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram16_left = true :=
  Tree.checkToFrom_close_eq box5620_3_gram17_run (by decide +kernel)

private def box5620_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram16_right.bind (run row5620Orientation.signs 8 0x21844283217371928162429143818261823142708130213074a972a932a9a39783969286a2958194a293748395a280629832829198418031))).map Grid.toRows)
private def box5620_3_gram18_run0 : Option (Grid 12) := box5620_3_gram18_run0Rows.map Grid.ofRows
private theorem box5620_3_gram18_run0_eq : (box5620_3_gram16_right.bind (run row5620Orientation.signs 8 0x21844283217371928162429143818261823142708130213074a972a932a9a39783969286a2958194a293748395a280629832829198418031)) = box5620_3_gram18_run0 := by decide +kernel

private def box5620_3_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram18_run0.bind (run row5620Orientation.signs 8 0x21844283217371928162429143818261823142708130213074a972a932a9a39783969286a2958194))).map Grid.toRows)
private def box5620_3_gram18_run8 : Option (Grid 12) := box5620_3_gram18_run8Rows.map Grid.ofRows
private theorem box5620_3_gram18_run8_eq : (box5620_3_gram18_run0.bind (run row5620Orientation.signs 8 0x21844283217371928162429143818261823142708130213074a972a932a9a39783969286a2958194)) = box5620_3_gram18_run8 := by decide +kernel

private def box5620_3_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram18_run8.bind (run row5620Orientation.signs 8 0x218442832173719281624291438182618231427081302130))).map Grid.toRows)
private def box5620_3_gram18_run16 : Option (Grid 12) := box5620_3_gram18_run16Rows.map Grid.ofRows
private theorem box5620_3_gram18_run16_eq : (box5620_3_gram18_run8.bind (run row5620Orientation.signs 8 0x218442832173719281624291438182618231427081302130)) = box5620_3_gram18_run16 := by decide +kernel

private def box5620_3_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram18_run16.bind (run row5620Orientation.signs 4 0x2184428321737192))).map Grid.toRows)
private def box5620_3_gram18_run24 : Option (Grid 12) := box5620_3_gram18_run24Rows.map Grid.ofRows
private theorem box5620_3_gram18_run24_eq : (box5620_3_gram18_run16.bind (run row5620Orientation.signs 4 0x2184428321737192)) = box5620_3_gram18_run24 := by decide +kernel

private theorem box5620_3_gram18_run : box5620_3_gram16_right.bind (run row5620Orientation.signs 28 0x21844283217371928162429143818261823142708130213074a972a932a9a39783969286a2958194a293748395a280629832829198418031) = box5620_3_gram18_run24 :=
  run_from_eq row5620Orientation.signs 8 20 0x21844283217371928162429143818261823142708130213074a972a932a9a39783969286a2958194a293748395a280629832829198418031 box5620_3_gram18_run0_eq (run_from_eq row5620Orientation.signs 8 12 0x21844283217371928162429143818261823142708130213074a972a932a9a39783969286a2958194 box5620_3_gram18_run8_eq (run_from_eq row5620Orientation.signs 8 4 0x218442832173719281624291438182618231427081302130 box5620_3_gram18_run16_eq (box5620_3_gram18_run24_eq)))

def box5620_3_gram18 : Tree 12 := .close 28 0x21844283217371928162429143818261823142708130213074a972a932a9a39783969286a2958194a293748395a280629832829198418031
private theorem box5620_3_gram18_checked : box5620_3_gram18.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram16_right = true :=
  Tree.checkToFrom_close_eq box5620_3_gram18_run (by decide +kernel)

def box5620_3_gram16 : Tree 12 := .split 70 0x83969286a2958194a29395a281629832829198419286a2958194a29381629832829198419286819495a28162983282919841928681948162983282919841429092868194a29381629832829198419286819481629832829198418194816298328291984181948162983282919841819481629832829198418162829198418194816298328291819440919261 3 9 (-148601057991840) box5620_3_gram17 box5620_3_gram18
private theorem box5620_3_gram16_checked : box5620_3_gram16.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram14_right = true :=
  Tree.checkToFrom_split_eq box5620_3_gram16_run box5620_3_gram16_left_eq box5620_3_gram16_right_eq box5620_3_gram17_checked box5620_3_gram18_checked

def box5620_3_gram14 : Tree 12 := .split 2 0xa3979832 1 9 (38941188872765) box5620_3_gram15 box5620_3_gram16
private theorem box5620_3_gram14_checked : box5620_3_gram14.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram13_left = true :=
  Tree.checkToFrom_split_eq box5620_3_gram14_run box5620_3_gram14_left_eq box5620_3_gram14_right_eq box5620_3_gram15_checked box5620_3_gram16_checked

private def box5620_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram13_right.bind (run row5620Orientation.signs 1 0xa397))).map Grid.toRows)
private def box5620_3_gram19_run0 : Option (Grid 12) := box5620_3_gram19_run0Rows.map Grid.ofRows
private theorem box5620_3_gram19_run0_eq : (box5620_3_gram13_right.bind (run row5620Orientation.signs 1 0xa397)) = box5620_3_gram19_run0 := by decide +kernel

private theorem box5620_3_gram19_run : box5620_3_gram13_right.bind (run row5620Orientation.signs 1 0xa397) = box5620_3_gram19_run0 :=
  box5620_3_gram19_run0_eq

private def box5620_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram19_run0 0 0 1 9 (38941188872765) false).map Grid.toRows)
private def box5620_3_gram19_left : Option (Grid 12) := box5620_3_gram19_leftRows.map Grid.ofRows
private theorem box5620_3_gram19_left_eq : splitChild? row5620Orientation.signs box5620_3_gram19_run0 0 0 1 9 (38941188872765) false = box5620_3_gram19_left := by decide +kernel

private def box5620_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram19_run0 0 0 1 9 (38941188872765) true).map Grid.toRows)
private def box5620_3_gram19_right : Option (Grid 12) := box5620_3_gram19_rightRows.map Grid.ofRows
private theorem box5620_3_gram19_right_eq : splitChild? row5620Orientation.signs box5620_3_gram19_run0 0 0 1 9 (38941188872765) true = box5620_3_gram19_right := by decide +kernel

private def box5620_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram19_left.bind (run row5620Orientation.signs 4 0x937272a972939261))).map Grid.toRows)
private def box5620_3_gram20_run0 : Option (Grid 12) := box5620_3_gram20_run0Rows.map Grid.ofRows
private theorem box5620_3_gram20_run0_eq : (box5620_3_gram19_left.bind (run row5620Orientation.signs 4 0x937272a972939261)) = box5620_3_gram20_run0 := by decide +kernel

private theorem box5620_3_gram20_run : box5620_3_gram19_left.bind (run row5620Orientation.signs 4 0x937272a972939261) = box5620_3_gram20_run0 :=
  box5620_3_gram20_run0_eq

def box5620_3_gram20 : Tree 12 := .close 4 0x937272a972939261
private theorem box5620_3_gram20_checked : box5620_3_gram20.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram19_left = true :=
  Tree.checkToFrom_close_eq box5620_3_gram20_run (by decide +kernel)

private def box5620_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram19_right.bind (run row5620Orientation.signs 8 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a9a2979286a295819495a2816298328291984172a9a2979286a2958194729381629832829198419286819495a2816298328291984172a9928681948162983282919841819481629832829198418194816298328291984181948162983282919841816282918194983282918194a293))).map Grid.toRows)
private def box5620_3_gram21_run0 : Option (Grid 12) := box5620_3_gram21_run0Rows.map Grid.ofRows
private theorem box5620_3_gram21_run0_eq : (box5620_3_gram19_right.bind (run row5620Orientation.signs 8 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a9a2979286a295819495a2816298328291984172a9a2979286a2958194729381629832829198419286819495a2816298328291984172a9928681948162983282919841819481629832829198418194816298328291984181948162983282919841816282918194983282918194a293)) = box5620_3_gram21_run0 := by decide +kernel

private def box5620_3_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram21_run0.bind (run row5620Orientation.signs 8 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a9a2979286a295819495a2816298328291984172a9a2979286a2958194729381629832829198419286819495a2816298328291984172a992868194816298328291984181948162983282919841819481629832829198418194816298328291))).map Grid.toRows)
private def box5620_3_gram21_run8 : Option (Grid 12) := box5620_3_gram21_run8Rows.map Grid.ofRows
private theorem box5620_3_gram21_run8_eq : (box5620_3_gram21_run0.bind (run row5620Orientation.signs 8 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a9a2979286a295819495a2816298328291984172a9a2979286a2958194729381629832829198419286819495a2816298328291984172a992868194816298328291984181948162983282919841819481629832829198418194816298328291)) = box5620_3_gram21_run8 := by decide +kernel

private def box5620_3_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram21_run8.bind (run row5620Orientation.signs 8 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a9a2979286a295819495a2816298328291984172a9a2979286a2958194729381629832829198419286819495a2816298328291984172a9928681948162983282919841819481629832829198418194))).map Grid.toRows)
private def box5620_3_gram21_run16 : Option (Grid 12) := box5620_3_gram21_run16Rows.map Grid.ofRows
private theorem box5620_3_gram21_run16_eq : (box5620_3_gram21_run8.bind (run row5620Orientation.signs 8 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a9a2979286a295819495a2816298328291984172a9a2979286a2958194729381629832829198419286819495a2816298328291984172a9928681948162983282919841819481629832829198418194)) = box5620_3_gram21_run16 := by decide +kernel

private def box5620_3_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram21_run16.bind (run row5620Orientation.signs 8 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a9a2979286a295819495a2816298328291984172a9a2979286a2958194729381629832829198419286819495a2816298328291984172a99286819481629832))).map Grid.toRows)
private def box5620_3_gram21_run24 : Option (Grid 12) := box5620_3_gram21_run24Rows.map Grid.ofRows
private theorem box5620_3_gram21_run24_eq : (box5620_3_gram21_run16.bind (run row5620Orientation.signs 8 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a9a2979286a295819495a2816298328291984172a9a2979286a2958194729381629832829198419286819495a2816298328291984172a99286819481629832)) = box5620_3_gram21_run24 := by decide +kernel

private def box5620_3_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram21_run24.bind (run row5620Orientation.signs 8 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a9a2979286a295819495a2816298328291984172a9a2979286a2958194729381629832829198419286819495a28162))).map Grid.toRows)
private def box5620_3_gram21_run32 : Option (Grid 12) := box5620_3_gram21_run32Rows.map Grid.ofRows
private theorem box5620_3_gram21_run32_eq : (box5620_3_gram21_run24.bind (run row5620Orientation.signs 8 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a9a2979286a295819495a2816298328291984172a9a2979286a2958194729381629832829198419286819495a28162)) = box5620_3_gram21_run32 := by decide +kernel

private def box5620_3_gram21_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram21_run32.bind (run row5620Orientation.signs 8 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a9a2979286a295819495a2816298328291984172a9a2979286a29581947293))).map Grid.toRows)
private def box5620_3_gram21_run40 : Option (Grid 12) := box5620_3_gram21_run40Rows.map Grid.ofRows
private theorem box5620_3_gram21_run40_eq : (box5620_3_gram21_run32.bind (run row5620Orientation.signs 8 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a9a2979286a295819495a2816298328291984172a9a2979286a29581947293)) = box5620_3_gram21_run40 := by decide +kernel

private def box5620_3_gram21_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram21_run40.bind (run row5620Orientation.signs 8 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a9a2979286a295819495a281629832))).map Grid.toRows)
private def box5620_3_gram21_run48 : Option (Grid 12) := box5620_3_gram21_run48Rows.map Grid.ofRows
private theorem box5620_3_gram21_run48_eq : (box5620_3_gram21_run40.bind (run row5620Orientation.signs 8 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a9a2979286a295819495a281629832)) = box5620_3_gram21_run48 := by decide +kernel

private def box5620_3_gram21_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram21_run48.bind (run row5620Orientation.signs 8 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a28162983282919841))).map Grid.toRows)
private def box5620_3_gram21_run56 : Option (Grid 12) := box5620_3_gram21_run56Rows.map Grid.ofRows
private theorem box5620_3_gram21_run56_eq : (box5620_3_gram21_run48.bind (run row5620Orientation.signs 8 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a28162983282919841)) = box5620_3_gram21_run56 := by decide +kernel

private def box5620_3_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram21_run56.bind (run row5620Orientation.signs 8 0xa29783969286a2958194729395a2816298328291984172a9a2979286))).map Grid.toRows)
private def box5620_3_gram21_run64 : Option (Grid 12) := box5620_3_gram21_run64Rows.map Grid.ofRows
private theorem box5620_3_gram21_run64_eq : (box5620_3_gram21_run56.bind (run row5620Orientation.signs 8 0xa29783969286a2958194729395a2816298328291984172a9a2979286)) = box5620_3_gram21_run64 := by decide +kernel

private def box5620_3_gram21_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram21_run64.bind (run row5620Orientation.signs 6 0xa29783969286a29581947293))).map Grid.toRows)
private def box5620_3_gram21_run72 : Option (Grid 12) := box5620_3_gram21_run72Rows.map Grid.ofRows
private theorem box5620_3_gram21_run72_eq : (box5620_3_gram21_run64.bind (run row5620Orientation.signs 6 0xa29783969286a29581947293)) = box5620_3_gram21_run72 := by decide +kernel

private theorem box5620_3_gram21_run : box5620_3_gram19_right.bind (run row5620Orientation.signs 78 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a9a2979286a295819495a2816298328291984172a9a2979286a2958194729381629832829198419286819495a2816298328291984172a9928681948162983282919841819481629832829198418194816298328291984181948162983282919841816282918194983282918194a293) = box5620_3_gram21_run72 :=
  run_from_eq row5620Orientation.signs 8 70 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a9a2979286a295819495a2816298328291984172a9a2979286a2958194729381629832829198419286819495a2816298328291984172a9928681948162983282919841819481629832829198418194816298328291984181948162983282919841816282918194983282918194a293 box5620_3_gram21_run0_eq (run_from_eq row5620Orientation.signs 8 62 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a9a2979286a295819495a2816298328291984172a9a2979286a2958194729381629832829198419286819495a2816298328291984172a992868194816298328291984181948162983282919841819481629832829198418194816298328291 box5620_3_gram21_run8_eq (run_from_eq row5620Orientation.signs 8 54 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a9a2979286a295819495a2816298328291984172a9a2979286a2958194729381629832829198419286819495a2816298328291984172a9928681948162983282919841819481629832829198418194 box5620_3_gram21_run16_eq (run_from_eq row5620Orientation.signs 8 46 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a9a2979286a295819495a2816298328291984172a9a2979286a2958194729381629832829198419286819495a2816298328291984172a99286819481629832 box5620_3_gram21_run24_eq (run_from_eq row5620Orientation.signs 8 38 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a9a2979286a295819495a2816298328291984172a9a2979286a2958194729381629832829198419286819495a28162 box5620_3_gram21_run32_eq (run_from_eq row5620Orientation.signs 8 30 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a9a2979286a295819495a2816298328291984172a9a2979286a29581947293 box5620_3_gram21_run40_eq (run_from_eq row5620Orientation.signs 8 22 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a9a2979286a295819495a281629832 box5620_3_gram21_run48_eq (run_from_eq row5620Orientation.signs 8 14 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a28162983282919841 box5620_3_gram21_run56_eq (run_from_eq row5620Orientation.signs 8 6 0xa29783969286a2958194729395a2816298328291984172a9a2979286 box5620_3_gram21_run64_eq (box5620_3_gram21_run72_eq)))))))))

private def box5620_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram21_run72 0 0 3 9 (-148601057991840) false).map Grid.toRows)
private def box5620_3_gram21_left : Option (Grid 12) := box5620_3_gram21_leftRows.map Grid.ofRows
private theorem box5620_3_gram21_left_eq : splitChild? row5620Orientation.signs box5620_3_gram21_run72 0 0 3 9 (-148601057991840) false = box5620_3_gram21_left := by decide +kernel

private def box5620_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram21_run72 0 0 3 9 (-148601057991840) true).map Grid.toRows)
private def box5620_3_gram21_right : Option (Grid 12) := box5620_3_gram21_rightRows.map Grid.ofRows
private theorem box5620_3_gram21_right_eq : splitChild? row5620Orientation.signs box5620_3_gram21_run72 0 0 3 9 (-148601057991840) true = box5620_3_gram21_right := by decide +kernel

private def box5620_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram21_left.bind (run row5620Orientation.signs 8 0x321032a9a297928621947293428382919841429021908130839692868194906398438043806243914291409190318031))).map Grid.toRows)
private def box5620_3_gram22_run0 : Option (Grid 12) := box5620_3_gram22_run0Rows.map Grid.ofRows
private theorem box5620_3_gram22_run0_eq : (box5620_3_gram21_left.bind (run row5620Orientation.signs 8 0x321032a9a297928621947293428382919841429021908130839692868194906398438043806243914291409190318031)) = box5620_3_gram22_run0 := by decide +kernel

private def box5620_3_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram22_run0.bind (run row5620Orientation.signs 8 0x321032a9a2979286219472934283829198414290219081308396928681949063))).map Grid.toRows)
private def box5620_3_gram22_run8 : Option (Grid 12) := box5620_3_gram22_run8Rows.map Grid.ofRows
private theorem box5620_3_gram22_run8_eq : (box5620_3_gram22_run0.bind (run row5620Orientation.signs 8 0x321032a9a2979286219472934283829198414290219081308396928681949063)) = box5620_3_gram22_run8 := by decide +kernel

private def box5620_3_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram22_run8.bind (run row5620Orientation.signs 8 0x321032a9a29792862194729342838291))).map Grid.toRows)
private def box5620_3_gram22_run16 : Option (Grid 12) := box5620_3_gram22_run16Rows.map Grid.ofRows
private theorem box5620_3_gram22_run16_eq : (box5620_3_gram22_run8.bind (run row5620Orientation.signs 8 0x321032a9a29792862194729342838291)) = box5620_3_gram22_run16 := by decide +kernel

private theorem box5620_3_gram22_run : box5620_3_gram21_left.bind (run row5620Orientation.signs 24 0x321032a9a297928621947293428382919841429021908130839692868194906398438043806243914291409190318031) = box5620_3_gram22_run16 :=
  run_from_eq row5620Orientation.signs 8 16 0x321032a9a297928621947293428382919841429021908130839692868194906398438043806243914291409190318031 box5620_3_gram22_run0_eq (run_from_eq row5620Orientation.signs 8 8 0x321032a9a2979286219472934283829198414290219081308396928681949063 box5620_3_gram22_run8_eq (box5620_3_gram22_run16_eq))

def box5620_3_gram22 : Tree 12 := .close 24 0x321032a9a297928621947293428382919841429021908130839692868194906398438043806243914291409190318031
private theorem box5620_3_gram22_checked : box5620_3_gram22.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram21_left = true :=
  Tree.checkToFrom_close_eq box5620_3_gram22_run (by decide +kernel)

private def box5620_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram21_right.bind (run row5620Orientation.signs 8 0x72a992a79286a295729395a29372984198218130213072a932a9a39783969286a2958194a293829395a280629832829198418031))).map Grid.toRows)
private def box5620_3_gram23_run0 : Option (Grid 12) := box5620_3_gram23_run0Rows.map Grid.ofRows
private theorem box5620_3_gram23_run0_eq : (box5620_3_gram21_right.bind (run row5620Orientation.signs 8 0x72a992a79286a295729395a29372984198218130213072a932a9a39783969286a2958194a293829395a280629832829198418031)) = box5620_3_gram23_run0 := by decide +kernel

private def box5620_3_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram23_run0.bind (run row5620Orientation.signs 8 0x72a992a79286a295729395a29372984198218130213072a932a9a39783969286a2958194))).map Grid.toRows)
private def box5620_3_gram23_run8 : Option (Grid 12) := box5620_3_gram23_run8Rows.map Grid.ofRows
private theorem box5620_3_gram23_run8_eq : (box5620_3_gram23_run0.bind (run row5620Orientation.signs 8 0x72a992a79286a295729395a29372984198218130213072a932a9a39783969286a2958194)) = box5620_3_gram23_run8 := by decide +kernel

private def box5620_3_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram23_run8.bind (run row5620Orientation.signs 8 0x72a992a79286a295729395a29372984198218130))).map Grid.toRows)
private def box5620_3_gram23_run16 : Option (Grid 12) := box5620_3_gram23_run16Rows.map Grid.ofRows
private theorem box5620_3_gram23_run16_eq : (box5620_3_gram23_run8.bind (run row5620Orientation.signs 8 0x72a992a79286a295729395a29372984198218130)) = box5620_3_gram23_run16 := by decide +kernel

private def box5620_3_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram23_run16.bind (run row5620Orientation.signs 2 0x72a992a7))).map Grid.toRows)
private def box5620_3_gram23_run24 : Option (Grid 12) := box5620_3_gram23_run24Rows.map Grid.ofRows
private theorem box5620_3_gram23_run24_eq : (box5620_3_gram23_run16.bind (run row5620Orientation.signs 2 0x72a992a7)) = box5620_3_gram23_run24 := by decide +kernel

private theorem box5620_3_gram23_run : box5620_3_gram21_right.bind (run row5620Orientation.signs 26 0x72a992a79286a295729395a29372984198218130213072a932a9a39783969286a2958194a293829395a280629832829198418031) = box5620_3_gram23_run24 :=
  run_from_eq row5620Orientation.signs 8 18 0x72a992a79286a295729395a29372984198218130213072a932a9a39783969286a2958194a293829395a280629832829198418031 box5620_3_gram23_run0_eq (run_from_eq row5620Orientation.signs 8 10 0x72a992a79286a295729395a29372984198218130213072a932a9a39783969286a2958194 box5620_3_gram23_run8_eq (run_from_eq row5620Orientation.signs 8 2 0x72a992a79286a295729395a29372984198218130 box5620_3_gram23_run16_eq (box5620_3_gram23_run24_eq)))

def box5620_3_gram23 : Tree 12 := .close 26 0x72a992a79286a295729395a29372984198218130213072a932a9a39783969286a2958194a293829395a280629832829198418031
private theorem box5620_3_gram23_checked : box5620_3_gram23.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram21_right = true :=
  Tree.checkToFrom_close_eq box5620_3_gram23_run (by decide +kernel)

def box5620_3_gram21 : Tree 12 := .split 78 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a9a2979286a295819495a2816298328291984172a9a2979286a2958194729381629832829198419286819495a2816298328291984172a9928681948162983282919841819481629832829198418194816298328291984181948162983282919841816282918194983282918194a293 3 9 (-148601057991840) box5620_3_gram22 box5620_3_gram23
private theorem box5620_3_gram21_checked : box5620_3_gram21.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram19_right = true :=
  Tree.checkToFrom_split_eq box5620_3_gram21_run box5620_3_gram21_left_eq box5620_3_gram21_right_eq box5620_3_gram22_checked box5620_3_gram23_checked

def box5620_3_gram19 : Tree 12 := .split 1 0xa397 1 9 (38941188872765) box5620_3_gram20 box5620_3_gram21
private theorem box5620_3_gram19_checked : box5620_3_gram19.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram13_right = true :=
  Tree.checkToFrom_split_eq box5620_3_gram19_run box5620_3_gram19_left_eq box5620_3_gram19_right_eq box5620_3_gram20_checked box5620_3_gram21_checked

def box5620_3_gram13 : Tree 12 := .split 4 0x7263769382939063 7 9 (-181710956565045) box5620_3_gram14 box5620_3_gram19
private theorem box5620_3_gram13_checked : box5620_3_gram13.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box5620_3_gram13_run box5620_3_gram13_left_eq box5620_3_gram13_right_eq box5620_3_gram14_checked box5620_3_gram19_checked

def box5620_3_gram5 : Tree 12 := .split 0 0x0 3 9 (-167489247583308) box5620_3_gram6 box5620_3_gram13
private theorem box5620_3_gram5_checked : box5620_3_gram5.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box5620_3_gram5_run box5620_3_gram5_left_eq box5620_3_gram5_right_eq box5620_3_gram6_checked box5620_3_gram13_checked

private def box5620_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram4_right.bind (run row5620Orientation.signs 7 0x3210218681949821816282918194))).map Grid.toRows)
private def box5620_3_gram24_run0 : Option (Grid 12) := box5620_3_gram24_run0Rows.map Grid.ofRows
private theorem box5620_3_gram24_run0_eq : (box5620_3_gram4_right.bind (run row5620Orientation.signs 7 0x3210218681949821816282918194)) = box5620_3_gram24_run0 := by decide +kernel

private theorem box5620_3_gram24_run : box5620_3_gram4_right.bind (run row5620Orientation.signs 7 0x3210218681949821816282918194) = box5620_3_gram24_run0 :=
  box5620_3_gram24_run0_eq

def box5620_3_gram24 : Tree 12 := .close 7 0x3210218681949821816282918194
private theorem box5620_3_gram24_checked : box5620_3_gram24.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box5620_3_gram24_run (by decide +kernel)

def box5620_3_gram4 : Tree 12 := .split 0 0x0 1 9 (61054112588889) box5620_3_gram5 box5620_3_gram24
private theorem box5620_3_gram4_checked : box5620_3_gram4.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box5620_3_gram4_run box5620_3_gram4_left_eq box5620_3_gram4_right_eq box5620_3_gram5_checked box5620_3_gram24_checked

private def box5620_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram3_right.bind (run row5620Orientation.signs 2 0x72637693))).map Grid.toRows)
private def box5620_3_gram25_run0 : Option (Grid 12) := box5620_3_gram25_run0Rows.map Grid.ofRows
private theorem box5620_3_gram25_run0_eq : (box5620_3_gram3_right.bind (run row5620Orientation.signs 2 0x72637693)) = box5620_3_gram25_run0 := by decide +kernel

private theorem box5620_3_gram25_run : box5620_3_gram3_right.bind (run row5620Orientation.signs 2 0x72637693) = box5620_3_gram25_run0 :=
  box5620_3_gram25_run0_eq

private def box5620_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram25_run0 0 0 1 9 (61054112588889) false).map Grid.toRows)
private def box5620_3_gram25_left : Option (Grid 12) := box5620_3_gram25_leftRows.map Grid.ofRows
private theorem box5620_3_gram25_left_eq : splitChild? row5620Orientation.signs box5620_3_gram25_run0 0 0 1 9 (61054112588889) false = box5620_3_gram25_left := by decide +kernel

private def box5620_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram25_run0 0 0 1 9 (61054112588889) true).map Grid.toRows)
private def box5620_3_gram25_right : Option (Grid 12) := box5620_3_gram25_rightRows.map Grid.ofRows
private theorem box5620_3_gram25_right_eq : splitChild? row5620Orientation.signs box5620_3_gram25_run0 0 0 1 9 (61054112588889) true = box5620_3_gram25_right := by decide +kernel

private theorem box5620_3_gram26_run : box5620_3_gram25_left.bind (run row5620Orientation.signs 0 0x0) = box5620_3_gram25_left :=
  run_from_zero row5620Orientation.signs 0 box5620_3_gram25_left

private def box5620_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram25_left 0 0 3 9 (-167489247583308) false).map Grid.toRows)
private def box5620_3_gram26_left : Option (Grid 12) := box5620_3_gram26_leftRows.map Grid.ofRows
private theorem box5620_3_gram26_left_eq : splitChild? row5620Orientation.signs box5620_3_gram25_left 0 0 3 9 (-167489247583308) false = box5620_3_gram26_left := by decide +kernel

private def box5620_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram25_left 0 0 3 9 (-167489247583308) true).map Grid.toRows)
private def box5620_3_gram26_right : Option (Grid 12) := box5620_3_gram26_rightRows.map Grid.ofRows
private theorem box5620_3_gram26_right_eq : splitChild? row5620Orientation.signs box5620_3_gram25_left 0 0 3 9 (-167489247583308) true = box5620_3_gram26_right := by decide +kernel

private def box5620_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram26_left.bind (run row5620Orientation.signs 8 0x729072a99261903191737163a063a697a39776939063))).map Grid.toRows)
private def box5620_3_gram27_run0 : Option (Grid 12) := box5620_3_gram27_run0Rows.map Grid.ofRows
private theorem box5620_3_gram27_run0_eq : (box5620_3_gram26_left.bind (run row5620Orientation.signs 8 0x729072a99261903191737163a063a697a39776939063)) = box5620_3_gram27_run0 := by decide +kernel

private def box5620_3_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram27_run0.bind (run row5620Orientation.signs 3 0x729072a99261))).map Grid.toRows)
private def box5620_3_gram27_run8 : Option (Grid 12) := box5620_3_gram27_run8Rows.map Grid.ofRows
private theorem box5620_3_gram27_run8_eq : (box5620_3_gram27_run0.bind (run row5620Orientation.signs 3 0x729072a99261)) = box5620_3_gram27_run8 := by decide +kernel

private theorem box5620_3_gram27_run : box5620_3_gram26_left.bind (run row5620Orientation.signs 11 0x729072a99261903191737163a063a697a39776939063) = box5620_3_gram27_run8 :=
  run_from_eq row5620Orientation.signs 8 3 0x729072a99261903191737163a063a697a39776939063 box5620_3_gram27_run0_eq (box5620_3_gram27_run8_eq)

private def box5620_3_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram27_run8 0 0 7 9 (-134601616162645) false).map Grid.toRows)
private def box5620_3_gram27_left : Option (Grid 12) := box5620_3_gram27_leftRows.map Grid.ofRows
private theorem box5620_3_gram27_left_eq : splitChild? row5620Orientation.signs box5620_3_gram27_run8 0 0 7 9 (-134601616162645) false = box5620_3_gram27_left := by decide +kernel

private def box5620_3_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram27_run8 0 0 7 9 (-134601616162645) true).map Grid.toRows)
private def box5620_3_gram27_right : Option (Grid 12) := box5620_3_gram27_rightRows.map Grid.ofRows
private theorem box5620_3_gram27_right_eq : splitChild? row5620Orientation.signs box5620_3_gram27_run8 0 0 7 9 (-134601616162645) true = box5620_3_gram27_right := by decide +kernel

private def box5620_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram27_left.bind (run row5620Orientation.signs 8 0xa921a1902190a270a12072a992a7a097a295917395a27192a09270929072a291926190317290a190219072a9a176a295917395a27192a0929072926172a9a297a295a193917395a2719272a9a697a297))).map Grid.toRows)
private def box5620_3_gram28_run0 : Option (Grid 12) := box5620_3_gram28_run0Rows.map Grid.ofRows
private theorem box5620_3_gram28_run0_eq : (box5620_3_gram27_left.bind (run row5620Orientation.signs 8 0xa921a1902190a270a12072a992a7a097a295917395a27192a09270929072a291926190317290a190219072a9a176a295917395a27192a0929072926172a9a297a295a193917395a2719272a9a697a297)) = box5620_3_gram28_run0 := by decide +kernel

private def box5620_3_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram28_run0.bind (run row5620Orientation.signs 8 0xa921a1902190a270a12072a992a7a097a295917395a27192a09270929072a291926190317290a190219072a9a176a295917395a27192a0929072926172a9a297))).map Grid.toRows)
private def box5620_3_gram28_run8 : Option (Grid 12) := box5620_3_gram28_run8Rows.map Grid.ofRows
private theorem box5620_3_gram28_run8_eq : (box5620_3_gram28_run0.bind (run row5620Orientation.signs 8 0xa921a1902190a270a12072a992a7a097a295917395a27192a09270929072a291926190317290a190219072a9a176a295917395a27192a0929072926172a9a297)) = box5620_3_gram28_run8 := by decide +kernel

private def box5620_3_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram28_run8.bind (run row5620Orientation.signs 8 0xa921a1902190a270a12072a992a7a097a295917395a27192a09270929072a291926190317290a190219072a9a176a295))).map Grid.toRows)
private def box5620_3_gram28_run16 : Option (Grid 12) := box5620_3_gram28_run16Rows.map Grid.ofRows
private theorem box5620_3_gram28_run16_eq : (box5620_3_gram28_run8.bind (run row5620Orientation.signs 8 0xa921a1902190a270a12072a992a7a097a295917395a27192a09270929072a291926190317290a190219072a9a176a295)) = box5620_3_gram28_run16 := by decide +kernel

private def box5620_3_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram28_run16.bind (run row5620Orientation.signs 8 0xa921a1902190a270a12072a992a7a097a295917395a27192a09270929072a291))).map Grid.toRows)
private def box5620_3_gram28_run24 : Option (Grid 12) := box5620_3_gram28_run24Rows.map Grid.ofRows
private theorem box5620_3_gram28_run24_eq : (box5620_3_gram28_run16.bind (run row5620Orientation.signs 8 0xa921a1902190a270a12072a992a7a097a295917395a27192a09270929072a291)) = box5620_3_gram28_run24 := by decide +kernel

private def box5620_3_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram28_run24.bind (run row5620Orientation.signs 8 0xa921a1902190a270a12072a992a7a097))).map Grid.toRows)
private def box5620_3_gram28_run32 : Option (Grid 12) := box5620_3_gram28_run32Rows.map Grid.ofRows
private theorem box5620_3_gram28_run32_eq : (box5620_3_gram28_run24.bind (run row5620Orientation.signs 8 0xa921a1902190a270a12072a992a7a097)) = box5620_3_gram28_run32 := by decide +kernel

private theorem box5620_3_gram28_run : box5620_3_gram27_left.bind (run row5620Orientation.signs 40 0xa921a1902190a270a12072a992a7a097a295917395a27192a09270929072a291926190317290a190219072a9a176a295917395a27192a0929072926172a9a297a295a193917395a2719272a9a697a297) = box5620_3_gram28_run32 :=
  run_from_eq row5620Orientation.signs 8 32 0xa921a1902190a270a12072a992a7a097a295917395a27192a09270929072a291926190317290a190219072a9a176a295917395a27192a0929072926172a9a297a295a193917395a2719272a9a697a297 box5620_3_gram28_run0_eq (run_from_eq row5620Orientation.signs 8 24 0xa921a1902190a270a12072a992a7a097a295917395a27192a09270929072a291926190317290a190219072a9a176a295917395a27192a0929072926172a9a297 box5620_3_gram28_run8_eq (run_from_eq row5620Orientation.signs 8 16 0xa921a1902190a270a12072a992a7a097a295917395a27192a09270929072a291926190317290a190219072a9a176a295 box5620_3_gram28_run16_eq (run_from_eq row5620Orientation.signs 8 8 0xa921a1902190a270a12072a992a7a097a295917395a27192a09270929072a291 box5620_3_gram28_run24_eq (box5620_3_gram28_run32_eq))))

def box5620_3_gram28 : Tree 12 := .close 40 0xa921a1902190a270a12072a992a7a097a295917395a27192a09270929072a291926190317290a190219072a9a176a295917395a27192a0929072926172a9a297a295a193917395a2719272a9a697a297
private theorem box5620_3_gram28_checked : box5620_3_gram28.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram27_left = true :=
  Tree.checkToFrom_close_eq box5620_3_gram28_run (by decide +kernel)

private def box5620_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram27_right.bind (run row5620Orientation.signs 8 0x972072a59072759072a9a29595a250a2a092a291a176a295a173a16395a2a697a397a297a09776939073))).map Grid.toRows)
private def box5620_3_gram29_run0 : Option (Grid 12) := box5620_3_gram29_run0Rows.map Grid.ofRows
private theorem box5620_3_gram29_run0_eq : (box5620_3_gram27_right.bind (run row5620Orientation.signs 8 0x972072a59072759072a9a29595a250a2a092a291a176a295a173a16395a2a697a397a297a09776939073)) = box5620_3_gram29_run0 := by decide +kernel

private def box5620_3_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram29_run0.bind (run row5620Orientation.signs 8 0x972072a59072759072a9a29595a250a2a092a291a176a295a173))).map Grid.toRows)
private def box5620_3_gram29_run8 : Option (Grid 12) := box5620_3_gram29_run8Rows.map Grid.ofRows
private theorem box5620_3_gram29_run8_eq : (box5620_3_gram29_run0.bind (run row5620Orientation.signs 8 0x972072a59072759072a9a29595a250a2a092a291a176a295a173)) = box5620_3_gram29_run8 := by decide +kernel

private def box5620_3_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram29_run8.bind (run row5620Orientation.signs 5 0x972072a59072759072a9))).map Grid.toRows)
private def box5620_3_gram29_run16 : Option (Grid 12) := box5620_3_gram29_run16Rows.map Grid.ofRows
private theorem box5620_3_gram29_run16_eq : (box5620_3_gram29_run8.bind (run row5620Orientation.signs 5 0x972072a59072759072a9)) = box5620_3_gram29_run16 := by decide +kernel

private theorem box5620_3_gram29_run : box5620_3_gram27_right.bind (run row5620Orientation.signs 21 0x972072a59072759072a9a29595a250a2a092a291a176a295a173a16395a2a697a397a297a09776939073) = box5620_3_gram29_run16 :=
  run_from_eq row5620Orientation.signs 8 13 0x972072a59072759072a9a29595a250a2a092a291a176a295a173a16395a2a697a397a297a09776939073 box5620_3_gram29_run0_eq (run_from_eq row5620Orientation.signs 8 5 0x972072a59072759072a9a29595a250a2a092a291a176a295a173 box5620_3_gram29_run8_eq (box5620_3_gram29_run16_eq))

def box5620_3_gram29 : Tree 12 := .close 21 0x972072a59072759072a9a29595a250a2a092a291a176a295a173a16395a2a697a397a297a09776939073
private theorem box5620_3_gram29_checked : box5620_3_gram29.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram27_right = true :=
  Tree.checkToFrom_close_eq box5620_3_gram29_run (by decide +kernel)

def box5620_3_gram27 : Tree 12 := .split 11 0x729072a99261903191737163a063a697a39776939063 7 9 (-134601616162645) box5620_3_gram28 box5620_3_gram29
private theorem box5620_3_gram27_checked : box5620_3_gram27.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram26_left = true :=
  Tree.checkToFrom_split_eq box5620_3_gram27_run box5620_3_gram27_left_eq box5620_3_gram27_right_eq box5620_3_gram28_checked box5620_3_gram29_checked

private def box5620_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram26_right.bind (run row5620Orientation.signs 5 0x82638396983282939063))).map Grid.toRows)
private def box5620_3_gram30_run0 : Option (Grid 12) := box5620_3_gram30_run0Rows.map Grid.ofRows
private theorem box5620_3_gram30_run0_eq : (box5620_3_gram26_right.bind (run row5620Orientation.signs 5 0x82638396983282939063)) = box5620_3_gram30_run0 := by decide +kernel

private theorem box5620_3_gram30_run : box5620_3_gram26_right.bind (run row5620Orientation.signs 5 0x82638396983282939063) = box5620_3_gram30_run0 :=
  box5620_3_gram30_run0_eq

private def box5620_3_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram30_run0 0 0 7 9 (-134601616162645) false).map Grid.toRows)
private def box5620_3_gram30_left : Option (Grid 12) := box5620_3_gram30_leftRows.map Grid.ofRows
private theorem box5620_3_gram30_left_eq : splitChild? row5620Orientation.signs box5620_3_gram30_run0 0 0 7 9 (-134601616162645) false = box5620_3_gram30_left := by decide +kernel

private def box5620_3_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram30_run0 0 0 7 9 (-134601616162645) true).map Grid.toRows)
private def box5620_3_gram30_right : Option (Grid 12) := box5620_3_gram30_rightRows.map Grid.ofRows
private theorem box5620_3_gram30_right_eq : splitChild? row5620Orientation.signs box5620_3_gram30_run0 0 0 7 9 (-134601616162645) true = box5620_3_gram30_right := by decide +kernel

private def box5620_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram30_left.bind (run row5620Orientation.signs 5 0xa29595a2a293a3979832))).map Grid.toRows)
private def box5620_3_gram31_run0 : Option (Grid 12) := box5620_3_gram31_run0Rows.map Grid.ofRows
private theorem box5620_3_gram31_run0_eq : (box5620_3_gram30_left.bind (run row5620Orientation.signs 5 0xa29595a2a293a3979832)) = box5620_3_gram31_run0 := by decide +kernel

private theorem box5620_3_gram31_run : box5620_3_gram30_left.bind (run row5620Orientation.signs 5 0xa29595a2a293a3979832) = box5620_3_gram31_run0 :=
  box5620_3_gram31_run0_eq

private def box5620_3_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram31_run0 0 0 1 9 (38941188872765) false).map Grid.toRows)
private def box5620_3_gram31_left : Option (Grid 12) := box5620_3_gram31_leftRows.map Grid.ofRows
private theorem box5620_3_gram31_left_eq : splitChild? row5620Orientation.signs box5620_3_gram31_run0 0 0 1 9 (38941188872765) false = box5620_3_gram31_left := by decide +kernel

private def box5620_3_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram31_run0 0 0 1 9 (38941188872765) true).map Grid.toRows)
private def box5620_3_gram31_right : Option (Grid 12) := box5620_3_gram31_rightRows.map Grid.ofRows
private theorem box5620_3_gram31_right_eq : splitChild? row5620Orientation.signs box5620_3_gram31_run0 0 0 1 9 (38941188872765) true = box5620_3_gram31_right := by decide +kernel

private def box5620_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram31_left.bind (run row5620Orientation.signs 8 0x3172713272312130321072a93297a295729395a271929261213072a932a9a295a29395a29261))).map Grid.toRows)
private def box5620_3_gram32_run0 : Option (Grid 12) := box5620_3_gram32_run0Rows.map Grid.ofRows
private theorem box5620_3_gram32_run0_eq : (box5620_3_gram31_left.bind (run row5620Orientation.signs 8 0x3172713272312130321072a93297a295729395a271929261213072a932a9a295a29395a29261)) = box5620_3_gram32_run0 := by decide +kernel

private def box5620_3_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram32_run0.bind (run row5620Orientation.signs 8 0x3172713272312130321072a93297a295729395a27192))).map Grid.toRows)
private def box5620_3_gram32_run8 : Option (Grid 12) := box5620_3_gram32_run8Rows.map Grid.ofRows
private theorem box5620_3_gram32_run8_eq : (box5620_3_gram32_run0.bind (run row5620Orientation.signs 8 0x3172713272312130321072a93297a295729395a27192)) = box5620_3_gram32_run8 := by decide +kernel

private def box5620_3_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram32_run8.bind (run row5620Orientation.signs 3 0x317271327231))).map Grid.toRows)
private def box5620_3_gram32_run16 : Option (Grid 12) := box5620_3_gram32_run16Rows.map Grid.ofRows
private theorem box5620_3_gram32_run16_eq : (box5620_3_gram32_run8.bind (run row5620Orientation.signs 3 0x317271327231)) = box5620_3_gram32_run16 := by decide +kernel

private theorem box5620_3_gram32_run : box5620_3_gram31_left.bind (run row5620Orientation.signs 19 0x3172713272312130321072a93297a295729395a271929261213072a932a9a295a29395a29261) = box5620_3_gram32_run16 :=
  run_from_eq row5620Orientation.signs 8 11 0x3172713272312130321072a93297a295729395a271929261213072a932a9a295a29395a29261 box5620_3_gram32_run0_eq (run_from_eq row5620Orientation.signs 8 3 0x3172713272312130321072a93297a295729395a27192 box5620_3_gram32_run8_eq (box5620_3_gram32_run16_eq))

def box5620_3_gram32 : Tree 12 := .close 19 0x3172713272312130321072a93297a295729395a271929261213072a932a9a295a29395a29261
private theorem box5620_3_gram32_checked : box5620_3_gram32.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram31_left = true :=
  Tree.checkToFrom_close_eq box5620_3_gram32_run (by decide +kernel)

private def box5620_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram31_right.bind (run row5620Orientation.signs 8 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a99286a2958194a29395a281629832829198419286a2958194a29395a281629832829198419286a2958194a29381629832829198419286819495a281629832829198419286a295819495a2816298328291984181948162983282919841819481629832829198418194816298328291984181948162983282918194a2939261))).map Grid.toRows)
private def box5620_3_gram33_run0 : Option (Grid 12) := box5620_3_gram33_run0Rows.map Grid.ofRows
private theorem box5620_3_gram33_run0_eq : (box5620_3_gram31_right.bind (run row5620Orientation.signs 8 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a99286a2958194a29395a281629832829198419286a2958194a29395a281629832829198419286a2958194a29381629832829198419286819495a281629832829198419286a295819495a2816298328291984181948162983282919841819481629832829198418194816298328291984181948162983282918194a2939261)) = box5620_3_gram33_run0 := by decide +kernel

private def box5620_3_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram33_run0.bind (run row5620Orientation.signs 8 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a99286a2958194a29395a281629832829198419286a2958194a29395a281629832829198419286a2958194a29381629832829198419286819495a281629832829198419286a295819495a2816298328291984181948162983282919841819481629832829198418194816298328291))).map Grid.toRows)
private def box5620_3_gram33_run8 : Option (Grid 12) := box5620_3_gram33_run8Rows.map Grid.ofRows
private theorem box5620_3_gram33_run8_eq : (box5620_3_gram33_run0.bind (run row5620Orientation.signs 8 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a99286a2958194a29395a281629832829198419286a2958194a29395a281629832829198419286a2958194a29381629832829198419286819495a281629832829198419286a295819495a2816298328291984181948162983282919841819481629832829198418194816298328291)) = box5620_3_gram33_run8 := by decide +kernel

private def box5620_3_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram33_run8.bind (run row5620Orientation.signs 8 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a99286a2958194a29395a281629832829198419286a2958194a29395a281629832829198419286a2958194a29381629832829198419286819495a281629832829198419286a295819495a28162983282919841819481629832829198418194))).map Grid.toRows)
private def box5620_3_gram33_run16 : Option (Grid 12) := box5620_3_gram33_run16Rows.map Grid.ofRows
private theorem box5620_3_gram33_run16_eq : (box5620_3_gram33_run8.bind (run row5620Orientation.signs 8 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a99286a2958194a29395a281629832829198419286a2958194a29395a281629832829198419286a2958194a29381629832829198419286819495a281629832829198419286a295819495a28162983282919841819481629832829198418194)) = box5620_3_gram33_run16 := by decide +kernel

private def box5620_3_gram33_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram33_run16.bind (run row5620Orientation.signs 8 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a99286a2958194a29395a281629832829198419286a2958194a29395a281629832829198419286a2958194a29381629832829198419286819495a281629832829198419286a295819495a281629832))).map Grid.toRows)
private def box5620_3_gram33_run24 : Option (Grid 12) := box5620_3_gram33_run24Rows.map Grid.ofRows
private theorem box5620_3_gram33_run24_eq : (box5620_3_gram33_run16.bind (run row5620Orientation.signs 8 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a99286a2958194a29395a281629832829198419286a2958194a29395a281629832829198419286a2958194a29381629832829198419286819495a281629832829198419286a295819495a281629832)) = box5620_3_gram33_run24 := by decide +kernel

private def box5620_3_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram33_run24.bind (run row5620Orientation.signs 8 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a99286a2958194a29395a281629832829198419286a2958194a29395a281629832829198419286a2958194a29381629832829198419286819495a281629832))).map Grid.toRows)
private def box5620_3_gram33_run32 : Option (Grid 12) := box5620_3_gram33_run32Rows.map Grid.ofRows
private theorem box5620_3_gram33_run32_eq : (box5620_3_gram33_run24.bind (run row5620Orientation.signs 8 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a99286a2958194a29395a281629832829198419286a2958194a29395a281629832829198419286a2958194a29381629832829198419286819495a281629832)) = box5620_3_gram33_run32 := by decide +kernel

private def box5620_3_gram33_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram33_run32.bind (run row5620Orientation.signs 8 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a99286a2958194a29395a281629832829198419286a2958194a29395a281629832829198419286a2958194a2938162))).map Grid.toRows)
private def box5620_3_gram33_run40 : Option (Grid 12) := box5620_3_gram33_run40Rows.map Grid.ofRows
private theorem box5620_3_gram33_run40_eq : (box5620_3_gram33_run32.bind (run row5620Orientation.signs 8 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a99286a2958194a29395a281629832829198419286a2958194a29395a281629832829198419286a2958194a2938162)) = box5620_3_gram33_run40 := by decide +kernel

private def box5620_3_gram33_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram33_run40.bind (run row5620Orientation.signs 8 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a99286a2958194a29395a281629832829198419286a2958194a29395a28162))).map Grid.toRows)
private def box5620_3_gram33_run48 : Option (Grid 12) := box5620_3_gram33_run48Rows.map Grid.ofRows
private theorem box5620_3_gram33_run48_eq : (box5620_3_gram33_run40.bind (run row5620Orientation.signs 8 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a99286a2958194a29395a281629832829198419286a2958194a29395a28162)) = box5620_3_gram33_run48 := by decide +kernel

private def box5620_3_gram33_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram33_run48.bind (run row5620Orientation.signs 8 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a99286a2958194a29395a281629832))).map Grid.toRows)
private def box5620_3_gram33_run56 : Option (Grid 12) := box5620_3_gram33_run56Rows.map Grid.ofRows
private theorem box5620_3_gram33_run56_eq : (box5620_3_gram33_run48.bind (run row5620Orientation.signs 8 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a99286a2958194a29395a281629832)) = box5620_3_gram33_run56 := by decide +kernel

private def box5620_3_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram33_run56.bind (run row5620Orientation.signs 8 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a28162983282919841))).map Grid.toRows)
private def box5620_3_gram33_run64 : Option (Grid 12) := box5620_3_gram33_run64Rows.map Grid.ofRows
private theorem box5620_3_gram33_run64_eq : (box5620_3_gram33_run56.bind (run row5620Orientation.signs 8 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a28162983282919841)) = box5620_3_gram33_run64 := by decide +kernel

private def box5620_3_gram33_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram33_run64.bind (run row5620Orientation.signs 8 0xa29783969286a2958194729395a2816298328291984172a9a2979286))).map Grid.toRows)
private def box5620_3_gram33_run72 : Option (Grid 12) := box5620_3_gram33_run72Rows.map Grid.ofRows
private theorem box5620_3_gram33_run72_eq : (box5620_3_gram33_run64.bind (run row5620Orientation.signs 8 0xa29783969286a2958194729395a2816298328291984172a9a2979286)) = box5620_3_gram33_run72 := by decide +kernel

private def box5620_3_gram33_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram33_run72.bind (run row5620Orientation.signs 6 0xa29783969286a29581947293))).map Grid.toRows)
private def box5620_3_gram33_run80 : Option (Grid 12) := box5620_3_gram33_run80Rows.map Grid.ofRows
private theorem box5620_3_gram33_run80_eq : (box5620_3_gram33_run72.bind (run row5620Orientation.signs 6 0xa29783969286a29581947293)) = box5620_3_gram33_run80 := by decide +kernel

private theorem box5620_3_gram33_run : box5620_3_gram31_right.bind (run row5620Orientation.signs 86 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a99286a2958194a29395a281629832829198419286a2958194a29395a281629832829198419286a2958194a29381629832829198419286819495a281629832829198419286a295819495a2816298328291984181948162983282919841819481629832829198418194816298328291984181948162983282918194a2939261) = box5620_3_gram33_run80 :=
  run_from_eq row5620Orientation.signs 8 78 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a99286a2958194a29395a281629832829198419286a2958194a29395a281629832829198419286a2958194a29381629832829198419286819495a281629832829198419286a295819495a2816298328291984181948162983282919841819481629832829198418194816298328291984181948162983282918194a2939261 box5620_3_gram33_run0_eq (run_from_eq row5620Orientation.signs 8 70 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a99286a2958194a29395a281629832829198419286a2958194a29395a281629832829198419286a2958194a29381629832829198419286819495a281629832829198419286a295819495a2816298328291984181948162983282919841819481629832829198418194816298328291 box5620_3_gram33_run8_eq (run_from_eq row5620Orientation.signs 8 62 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a99286a2958194a29395a281629832829198419286a2958194a29395a281629832829198419286a2958194a29381629832829198419286819495a281629832829198419286a295819495a28162983282919841819481629832829198418194 box5620_3_gram33_run16_eq (run_from_eq row5620Orientation.signs 8 54 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a99286a2958194a29395a281629832829198419286a2958194a29395a281629832829198419286a2958194a29381629832829198419286819495a281629832829198419286a295819495a281629832 box5620_3_gram33_run24_eq (run_from_eq row5620Orientation.signs 8 46 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a99286a2958194a29395a281629832829198419286a2958194a29395a281629832829198419286a2958194a29381629832829198419286819495a281629832 box5620_3_gram33_run32_eq (run_from_eq row5620Orientation.signs 8 38 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a99286a2958194a29395a281629832829198419286a2958194a29395a281629832829198419286a2958194a2938162 box5620_3_gram33_run40_eq (run_from_eq row5620Orientation.signs 8 30 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a99286a2958194a29395a281629832829198419286a2958194a29395a28162 box5620_3_gram33_run48_eq (run_from_eq row5620Orientation.signs 8 22 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a99286a2958194a29395a281629832 box5620_3_gram33_run56_eq (run_from_eq row5620Orientation.signs 8 14 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a28162983282919841 box5620_3_gram33_run64_eq (run_from_eq row5620Orientation.signs 8 6 0xa29783969286a2958194729395a2816298328291984172a9a2979286 box5620_3_gram33_run72_eq (box5620_3_gram33_run80_eq))))))))))

private def box5620_3_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram33_run80 0 0 3 9 (-148601057991840) false).map Grid.toRows)
private def box5620_3_gram33_left : Option (Grid 12) := box5620_3_gram33_leftRows.map Grid.ofRows
private theorem box5620_3_gram33_left_eq : splitChild? row5620Orientation.signs box5620_3_gram33_run80 0 0 3 9 (-148601057991840) false = box5620_3_gram33_left := by decide +kernel

private def box5620_3_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram33_run80 0 0 3 9 (-148601057991840) true).map Grid.toRows)
private def box5620_3_gram33_right : Option (Grid 12) := box5620_3_gram33_rightRows.map Grid.ofRows
private theorem box5620_3_gram33_right_eq : splitChild? row5620Orientation.signs box5620_3_gram33_run80 0 0 3 9 (-148601057991840) true = box5620_3_gram33_right := by decide +kernel

private def box5620_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram33_left.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a282919841429021908130a397a29783969286906398438043806243914291409190318031))).map Grid.toRows)
private def box5620_3_gram34_run0 : Option (Grid 12) := box5620_3_gram34_run0Rows.map Grid.ofRows
private theorem box5620_3_gram34_run0_eq : (box5620_3_gram33_left.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a282919841429021908130a397a29783969286906398438043806243914291409190318031)) = box5620_3_gram34_run0 := by decide +kernel

private def box5620_3_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram34_run0.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a282919841429021908130a397a297839692869063))).map Grid.toRows)
private def box5620_3_gram34_run8 : Option (Grid 12) := box5620_3_gram34_run8Rows.map Grid.ofRows
private theorem box5620_3_gram34_run8_eq : (box5620_3_gram34_run0.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a282919841429021908130a397a297839692869063)) = box5620_3_gram34_run8 := by decide +kernel

private def box5620_3_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram34_run8.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a282919841))).map Grid.toRows)
private def box5620_3_gram34_run16 : Option (Grid 12) := box5620_3_gram34_run16Rows.map Grid.ofRows
private theorem box5620_3_gram34_run16_eq : (box5620_3_gram34_run8.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a282919841)) = box5620_3_gram34_run16 := by decide +kernel

private def box5620_3_gram34_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram34_run16.bind (run row5620Orientation.signs 1 0x3210))).map Grid.toRows)
private def box5620_3_gram34_run24 : Option (Grid 12) := box5620_3_gram34_run24Rows.map Grid.ofRows
private theorem box5620_3_gram34_run24_eq : (box5620_3_gram34_run16.bind (run row5620Orientation.signs 1 0x3210)) = box5620_3_gram34_run24 := by decide +kernel

private theorem box5620_3_gram34_run : box5620_3_gram33_left.bind (run row5620Orientation.signs 25 0x321032a99286a2952194428395a282919841429021908130a397a29783969286906398438043806243914291409190318031) = box5620_3_gram34_run24 :=
  run_from_eq row5620Orientation.signs 8 17 0x321032a99286a2952194428395a282919841429021908130a397a29783969286906398438043806243914291409190318031 box5620_3_gram34_run0_eq (run_from_eq row5620Orientation.signs 8 9 0x321032a99286a2952194428395a282919841429021908130a397a297839692869063 box5620_3_gram34_run8_eq (run_from_eq row5620Orientation.signs 8 1 0x321032a99286a2952194428395a282919841 box5620_3_gram34_run16_eq (box5620_3_gram34_run24_eq)))

def box5620_3_gram34 : Tree 12 := .close 25 0x321032a99286a2952194428395a282919841429021908130a397a29783969286906398438043806243914291409190318031
private theorem box5620_3_gram34_checked : box5620_3_gram34.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram33_left = true :=
  Tree.checkToFrom_close_eq box5620_3_gram34_run (by decide +kernel)

private def box5620_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram33_right.bind (run row5620Orientation.signs 8 0x321032a992a7a29792862186a2958194729395a2984198218130213072a932a9a39783969286a2958194a293829395a280629832829198418031))).map Grid.toRows)
private def box5620_3_gram35_run0 : Option (Grid 12) := box5620_3_gram35_run0Rows.map Grid.ofRows
private theorem box5620_3_gram35_run0_eq : (box5620_3_gram33_right.bind (run row5620Orientation.signs 8 0x321032a992a7a29792862186a2958194729395a2984198218130213072a932a9a39783969286a2958194a293829395a280629832829198418031)) = box5620_3_gram35_run0 := by decide +kernel

private def box5620_3_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram35_run0.bind (run row5620Orientation.signs 8 0x321032a992a7a29792862186a2958194729395a2984198218130213072a932a9a39783969286a2958194))).map Grid.toRows)
private def box5620_3_gram35_run8 : Option (Grid 12) := box5620_3_gram35_run8Rows.map Grid.ofRows
private theorem box5620_3_gram35_run8_eq : (box5620_3_gram35_run0.bind (run row5620Orientation.signs 8 0x321032a992a7a29792862186a2958194729395a2984198218130213072a932a9a39783969286a2958194)) = box5620_3_gram35_run8 := by decide +kernel

private def box5620_3_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram35_run8.bind (run row5620Orientation.signs 8 0x321032a992a7a29792862186a2958194729395a2984198218130))).map Grid.toRows)
private def box5620_3_gram35_run16 : Option (Grid 12) := box5620_3_gram35_run16Rows.map Grid.ofRows
private theorem box5620_3_gram35_run16_eq : (box5620_3_gram35_run8.bind (run row5620Orientation.signs 8 0x321032a992a7a29792862186a2958194729395a2984198218130)) = box5620_3_gram35_run16 := by decide +kernel

private def box5620_3_gram35_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram35_run16.bind (run row5620Orientation.signs 5 0x321032a992a7a2979286))).map Grid.toRows)
private def box5620_3_gram35_run24 : Option (Grid 12) := box5620_3_gram35_run24Rows.map Grid.ofRows
private theorem box5620_3_gram35_run24_eq : (box5620_3_gram35_run16.bind (run row5620Orientation.signs 5 0x321032a992a7a2979286)) = box5620_3_gram35_run24 := by decide +kernel

private theorem box5620_3_gram35_run : box5620_3_gram33_right.bind (run row5620Orientation.signs 29 0x321032a992a7a29792862186a2958194729395a2984198218130213072a932a9a39783969286a2958194a293829395a280629832829198418031) = box5620_3_gram35_run24 :=
  run_from_eq row5620Orientation.signs 8 21 0x321032a992a7a29792862186a2958194729395a2984198218130213072a932a9a39783969286a2958194a293829395a280629832829198418031 box5620_3_gram35_run0_eq (run_from_eq row5620Orientation.signs 8 13 0x321032a992a7a29792862186a2958194729395a2984198218130213072a932a9a39783969286a2958194 box5620_3_gram35_run8_eq (run_from_eq row5620Orientation.signs 8 5 0x321032a992a7a29792862186a2958194729395a2984198218130 box5620_3_gram35_run16_eq (box5620_3_gram35_run24_eq)))

def box5620_3_gram35 : Tree 12 := .close 29 0x321032a992a7a29792862186a2958194729395a2984198218130213072a932a9a39783969286a2958194a293829395a280629832829198418031
private theorem box5620_3_gram35_checked : box5620_3_gram35.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram33_right = true :=
  Tree.checkToFrom_close_eq box5620_3_gram35_run (by decide +kernel)

def box5620_3_gram33 : Tree 12 := .split 86 0xa29783969286a2958194729395a2816298328291984172a9a2979286a2958194729395a2816298328291984172a99286a2958194a29395a281629832829198419286a2958194a29395a281629832829198419286a2958194a29381629832829198419286819495a281629832829198419286a295819495a2816298328291984181948162983282919841819481629832829198418194816298328291984181948162983282918194a2939261 3 9 (-148601057991840) box5620_3_gram34 box5620_3_gram35
private theorem box5620_3_gram33_checked : box5620_3_gram33.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram31_right = true :=
  Tree.checkToFrom_split_eq box5620_3_gram33_run box5620_3_gram33_left_eq box5620_3_gram33_right_eq box5620_3_gram34_checked box5620_3_gram35_checked

def box5620_3_gram31 : Tree 12 := .split 5 0xa29595a2a293a3979832 1 9 (38941188872765) box5620_3_gram32 box5620_3_gram33
private theorem box5620_3_gram31_checked : box5620_3_gram31.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram30_left = true :=
  Tree.checkToFrom_split_eq box5620_3_gram31_run box5620_3_gram31_left_eq box5620_3_gram31_right_eq box5620_3_gram32_checked box5620_3_gram33_checked

private def box5620_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram30_right.bind (run row5620Orientation.signs 8 0xa29595a2a297a17672a5a1737163a697a39776937293))).map Grid.toRows)
private def box5620_3_gram36_run0 : Option (Grid 12) := box5620_3_gram36_run0Rows.map Grid.ofRows
private theorem box5620_3_gram36_run0_eq : (box5620_3_gram30_right.bind (run row5620Orientation.signs 8 0xa29595a2a297a17672a5a1737163a697a39776937293)) = box5620_3_gram36_run0 := by decide +kernel

private def box5620_3_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram36_run0.bind (run row5620Orientation.signs 3 0xa29595a2a297))).map Grid.toRows)
private def box5620_3_gram36_run8 : Option (Grid 12) := box5620_3_gram36_run8Rows.map Grid.ofRows
private theorem box5620_3_gram36_run8_eq : (box5620_3_gram36_run0.bind (run row5620Orientation.signs 3 0xa29595a2a297)) = box5620_3_gram36_run8 := by decide +kernel

private theorem box5620_3_gram36_run : box5620_3_gram30_right.bind (run row5620Orientation.signs 11 0xa29595a2a297a17672a5a1737163a697a39776937293) = box5620_3_gram36_run8 :=
  run_from_eq row5620Orientation.signs 8 3 0xa29595a2a297a17672a5a1737163a697a39776937293 box5620_3_gram36_run0_eq (box5620_3_gram36_run8_eq)

private def box5620_3_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram36_run8 0 0 1 9 (38941188872765) false).map Grid.toRows)
private def box5620_3_gram36_left : Option (Grid 12) := box5620_3_gram36_leftRows.map Grid.ofRows
private theorem box5620_3_gram36_left_eq : splitChild? row5620Orientation.signs box5620_3_gram36_run8 0 0 1 9 (38941188872765) false = box5620_3_gram36_left := by decide +kernel

private def box5620_3_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram36_run8 0 0 1 9 (38941188872765) true).map Grid.toRows)
private def box5620_3_gram36_right : Option (Grid 12) := box5620_3_gram36_rightRows.map Grid.ofRows
private theorem box5620_3_gram36_right_eq : splitChild? row5620Orientation.signs box5620_3_gram36_run8 0 0 1 9 (38941188872765) true = box5620_3_gram36_right := by decide +kernel

private def box5620_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram36_left.bind (run row5620Orientation.signs 8 0x3120329772a5a2919261759021303297a295a17395a2719290725062a132a29192613261219072a9a176a29595a2a29192617190))).map Grid.toRows)
private def box5620_3_gram37_run0 : Option (Grid 12) := box5620_3_gram37_run0Rows.map Grid.ofRows
private theorem box5620_3_gram37_run0_eq : (box5620_3_gram36_left.bind (run row5620Orientation.signs 8 0x3120329772a5a2919261759021303297a295a17395a2719290725062a132a29192613261219072a9a176a29595a2a29192617190)) = box5620_3_gram37_run0 := by decide +kernel

private def box5620_3_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram37_run0.bind (run row5620Orientation.signs 8 0x3120329772a5a2919261759021303297a295a17395a2719290725062a132a29192613261))).map Grid.toRows)
private def box5620_3_gram37_run8 : Option (Grid 12) := box5620_3_gram37_run8Rows.map Grid.ofRows
private theorem box5620_3_gram37_run8_eq : (box5620_3_gram37_run0.bind (run row5620Orientation.signs 8 0x3120329772a5a2919261759021303297a295a17395a2719290725062a132a29192613261)) = box5620_3_gram37_run8 := by decide +kernel

private def box5620_3_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram37_run8.bind (run row5620Orientation.signs 8 0x3120329772a5a2919261759021303297a295a173))).map Grid.toRows)
private def box5620_3_gram37_run16 : Option (Grid 12) := box5620_3_gram37_run16Rows.map Grid.ofRows
private theorem box5620_3_gram37_run16_eq : (box5620_3_gram37_run8.bind (run row5620Orientation.signs 8 0x3120329772a5a2919261759021303297a295a173)) = box5620_3_gram37_run16 := by decide +kernel

private def box5620_3_gram37_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram37_run16.bind (run row5620Orientation.signs 2 0x31203297))).map Grid.toRows)
private def box5620_3_gram37_run24 : Option (Grid 12) := box5620_3_gram37_run24Rows.map Grid.ofRows
private theorem box5620_3_gram37_run24_eq : (box5620_3_gram37_run16.bind (run row5620Orientation.signs 2 0x31203297)) = box5620_3_gram37_run24 := by decide +kernel

private theorem box5620_3_gram37_run : box5620_3_gram36_left.bind (run row5620Orientation.signs 26 0x3120329772a5a2919261759021303297a295a17395a2719290725062a132a29192613261219072a9a176a29595a2a29192617190) = box5620_3_gram37_run24 :=
  run_from_eq row5620Orientation.signs 8 18 0x3120329772a5a2919261759021303297a295a17395a2719290725062a132a29192613261219072a9a176a29595a2a29192617190 box5620_3_gram37_run0_eq (run_from_eq row5620Orientation.signs 8 10 0x3120329772a5a2919261759021303297a295a17395a2719290725062a132a29192613261 box5620_3_gram37_run8_eq (run_from_eq row5620Orientation.signs 8 2 0x3120329772a5a2919261759021303297a295a173 box5620_3_gram37_run16_eq (box5620_3_gram37_run24_eq)))

def box5620_3_gram37 : Tree 12 := .close 26 0x3120329772a5a2919261759021303297a295a17395a2719290725062a132a29192613261219072a9a176a29595a2a29192617190
private theorem box5620_3_gram37_checked : box5620_3_gram37.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram36_left = true :=
  Tree.checkToFrom_close_eq box5620_3_gram37_run (by decide +kernel)

private def box5620_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram36_right.bind (run row5620Orientation.signs 8 0x8194816298328291984183969286819481629832829198418194816298328291984181948162983282919841816282918194983282918194))).map Grid.toRows)
private def box5620_3_gram38_run0 : Option (Grid 12) := box5620_3_gram38_run0Rows.map Grid.ofRows
private theorem box5620_3_gram38_run0_eq : (box5620_3_gram36_right.bind (run row5620Orientation.signs 8 0x8194816298328291984183969286819481629832829198418194816298328291984181948162983282919841816282918194983282918194)) = box5620_3_gram38_run0 := by decide +kernel

private def box5620_3_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram38_run0.bind (run row5620Orientation.signs 8 0x81948162983282919841839692868194816298328291984181948162983282919841819481629832))).map Grid.toRows)
private def box5620_3_gram38_run8 : Option (Grid 12) := box5620_3_gram38_run8Rows.map Grid.ofRows
private theorem box5620_3_gram38_run8_eq : (box5620_3_gram38_run0.bind (run row5620Orientation.signs 8 0x81948162983282919841839692868194816298328291984181948162983282919841819481629832)) = box5620_3_gram38_run8 := by decide +kernel

private def box5620_3_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram38_run8.bind (run row5620Orientation.signs 8 0x819481629832829198418396928681948162983282919841))).map Grid.toRows)
private def box5620_3_gram38_run16 : Option (Grid 12) := box5620_3_gram38_run16Rows.map Grid.ofRows
private theorem box5620_3_gram38_run16_eq : (box5620_3_gram38_run8.bind (run row5620Orientation.signs 8 0x819481629832829198418396928681948162983282919841)) = box5620_3_gram38_run16 := by decide +kernel

private def box5620_3_gram38_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram38_run16.bind (run row5620Orientation.signs 4 0x8194816298328291))).map Grid.toRows)
private def box5620_3_gram38_run24 : Option (Grid 12) := box5620_3_gram38_run24Rows.map Grid.ofRows
private theorem box5620_3_gram38_run24_eq : (box5620_3_gram38_run16.bind (run row5620Orientation.signs 4 0x8194816298328291)) = box5620_3_gram38_run24 := by decide +kernel

private theorem box5620_3_gram38_run : box5620_3_gram36_right.bind (run row5620Orientation.signs 28 0x8194816298328291984183969286819481629832829198418194816298328291984181948162983282919841816282918194983282918194) = box5620_3_gram38_run24 :=
  run_from_eq row5620Orientation.signs 8 20 0x8194816298328291984183969286819481629832829198418194816298328291984181948162983282919841816282918194983282918194 box5620_3_gram38_run0_eq (run_from_eq row5620Orientation.signs 8 12 0x81948162983282919841839692868194816298328291984181948162983282919841819481629832 box5620_3_gram38_run8_eq (run_from_eq row5620Orientation.signs 8 4 0x819481629832829198418396928681948162983282919841 box5620_3_gram38_run16_eq (box5620_3_gram38_run24_eq)))

private def box5620_3_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram38_run24 0 0 3 9 (-148601057991840) false).map Grid.toRows)
private def box5620_3_gram38_left : Option (Grid 12) := box5620_3_gram38_leftRows.map Grid.ofRows
private theorem box5620_3_gram38_left_eq : splitChild? row5620Orientation.signs box5620_3_gram38_run24 0 0 3 9 (-148601057991840) false = box5620_3_gram38_left := by decide +kernel

private def box5620_3_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram38_run24 0 0 3 9 (-148601057991840) true).map Grid.toRows)
private def box5620_3_gram38_right : Option (Grid 12) := box5620_3_gram38_rightRows.map Grid.ofRows
private theorem box5620_3_gram38_right_eq : splitChild? row5620Orientation.signs box5620_3_gram38_run24 0 0 3 9 (-148601057991840) true = box5620_3_gram38_right := by decide +kernel

private def box5620_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram38_left.bind (run row5620Orientation.signs 8 0x312032a99286a2952194428395a2a291829198414290219081304210a397839692868194a193408390639843804380624391409190318031))).map Grid.toRows)
private def box5620_3_gram39_run0 : Option (Grid 12) := box5620_3_gram39_run0Rows.map Grid.ofRows
private theorem box5620_3_gram39_run0_eq : (box5620_3_gram38_left.bind (run row5620Orientation.signs 8 0x312032a99286a2952194428395a2a291829198414290219081304210a397839692868194a193408390639843804380624391409190318031)) = box5620_3_gram39_run0 := by decide +kernel

private def box5620_3_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram39_run0.bind (run row5620Orientation.signs 8 0x312032a99286a2952194428395a2a291829198414290219081304210a397839692868194a1934083))).map Grid.toRows)
private def box5620_3_gram39_run8 : Option (Grid 12) := box5620_3_gram39_run8Rows.map Grid.ofRows
private theorem box5620_3_gram39_run8_eq : (box5620_3_gram39_run0.bind (run row5620Orientation.signs 8 0x312032a99286a2952194428395a2a291829198414290219081304210a397839692868194a1934083)) = box5620_3_gram39_run8 := by decide +kernel

private def box5620_3_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram39_run8.bind (run row5620Orientation.signs 8 0x312032a99286a2952194428395a2a2918291984142902190))).map Grid.toRows)
private def box5620_3_gram39_run16 : Option (Grid 12) := box5620_3_gram39_run16Rows.map Grid.ofRows
private theorem box5620_3_gram39_run16_eq : (box5620_3_gram39_run8.bind (run row5620Orientation.signs 8 0x312032a99286a2952194428395a2a2918291984142902190)) = box5620_3_gram39_run16 := by decide +kernel

private def box5620_3_gram39_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram39_run16.bind (run row5620Orientation.signs 4 0x312032a99286a295))).map Grid.toRows)
private def box5620_3_gram39_run24 : Option (Grid 12) := box5620_3_gram39_run24Rows.map Grid.ofRows
private theorem box5620_3_gram39_run24_eq : (box5620_3_gram39_run16.bind (run row5620Orientation.signs 4 0x312032a99286a295)) = box5620_3_gram39_run24 := by decide +kernel

private theorem box5620_3_gram39_run : box5620_3_gram38_left.bind (run row5620Orientation.signs 28 0x312032a99286a2952194428395a2a291829198414290219081304210a397839692868194a193408390639843804380624391409190318031) = box5620_3_gram39_run24 :=
  run_from_eq row5620Orientation.signs 8 20 0x312032a99286a2952194428395a2a291829198414290219081304210a397839692868194a193408390639843804380624391409190318031 box5620_3_gram39_run0_eq (run_from_eq row5620Orientation.signs 8 12 0x312032a99286a2952194428395a2a291829198414290219081304210a397839692868194a1934083 box5620_3_gram39_run8_eq (run_from_eq row5620Orientation.signs 8 4 0x312032a99286a2952194428395a2a2918291984142902190 box5620_3_gram39_run16_eq (box5620_3_gram39_run24_eq)))

def box5620_3_gram39 : Tree 12 := .close 28 0x312032a99286a2952194428395a2a291829198414290219081304210a397839692868194a193408390639843804380624391409190318031
private theorem box5620_3_gram39_checked : box5620_3_gram39.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram38_left = true :=
  Tree.checkToFrom_close_eq box5620_3_gram39_run (by decide +kernel)

private def box5620_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram38_right.bind (run row5620Orientation.signs 8 0x92819841982181302130321032a983969286a295819495a28062a291829198418031982181302130a397839632969286a176a2958194a6937693829395a280629832a291829198418031))).map Grid.toRows)
private def box5620_3_gram40_run0 : Option (Grid 12) := box5620_3_gram40_run0Rows.map Grid.ofRows
private theorem box5620_3_gram40_run0_eq : (box5620_3_gram38_right.bind (run row5620Orientation.signs 8 0x92819841982181302130321032a983969286a295819495a28062a291829198418031982181302130a397839632969286a176a2958194a6937693829395a280629832a291829198418031)) = box5620_3_gram40_run0 := by decide +kernel

private def box5620_3_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram40_run0.bind (run row5620Orientation.signs 8 0x92819841982181302130321032a983969286a295819495a28062a291829198418031982181302130a397839632969286a176a2958194a6937693))).map Grid.toRows)
private def box5620_3_gram40_run8 : Option (Grid 12) := box5620_3_gram40_run8Rows.map Grid.ofRows
private theorem box5620_3_gram40_run8_eq : (box5620_3_gram40_run0.bind (run row5620Orientation.signs 8 0x92819841982181302130321032a983969286a295819495a28062a291829198418031982181302130a397839632969286a176a2958194a6937693)) = box5620_3_gram40_run8 := by decide +kernel

private def box5620_3_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram40_run8.bind (run row5620Orientation.signs 8 0x92819841982181302130321032a983969286a295819495a28062a291829198418031982181302130a397))).map Grid.toRows)
private def box5620_3_gram40_run16 : Option (Grid 12) := box5620_3_gram40_run16Rows.map Grid.ofRows
private theorem box5620_3_gram40_run16_eq : (box5620_3_gram40_run8.bind (run row5620Orientation.signs 8 0x92819841982181302130321032a983969286a295819495a28062a291829198418031982181302130a397)) = box5620_3_gram40_run16 := by decide +kernel

private def box5620_3_gram40_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram40_run16.bind (run row5620Orientation.signs 8 0x92819841982181302130321032a983969286a295819495a28062))).map Grid.toRows)
private def box5620_3_gram40_run24 : Option (Grid 12) := box5620_3_gram40_run24Rows.map Grid.ofRows
private theorem box5620_3_gram40_run24_eq : (box5620_3_gram40_run16.bind (run row5620Orientation.signs 8 0x92819841982181302130321032a983969286a295819495a28062)) = box5620_3_gram40_run24 := by decide +kernel

private def box5620_3_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram40_run24.bind (run row5620Orientation.signs 5 0x92819841982181302130))).map Grid.toRows)
private def box5620_3_gram40_run32 : Option (Grid 12) := box5620_3_gram40_run32Rows.map Grid.ofRows
private theorem box5620_3_gram40_run32_eq : (box5620_3_gram40_run24.bind (run row5620Orientation.signs 5 0x92819841982181302130)) = box5620_3_gram40_run32 := by decide +kernel

private theorem box5620_3_gram40_run : box5620_3_gram38_right.bind (run row5620Orientation.signs 37 0x92819841982181302130321032a983969286a295819495a28062a291829198418031982181302130a397839632969286a176a2958194a6937693829395a280629832a291829198418031) = box5620_3_gram40_run32 :=
  run_from_eq row5620Orientation.signs 8 29 0x92819841982181302130321032a983969286a295819495a28062a291829198418031982181302130a397839632969286a176a2958194a6937693829395a280629832a291829198418031 box5620_3_gram40_run0_eq (run_from_eq row5620Orientation.signs 8 21 0x92819841982181302130321032a983969286a295819495a28062a291829198418031982181302130a397839632969286a176a2958194a6937693 box5620_3_gram40_run8_eq (run_from_eq row5620Orientation.signs 8 13 0x92819841982181302130321032a983969286a295819495a28062a291829198418031982181302130a397 box5620_3_gram40_run16_eq (run_from_eq row5620Orientation.signs 8 5 0x92819841982181302130321032a983969286a295819495a28062 box5620_3_gram40_run24_eq (box5620_3_gram40_run32_eq))))

def box5620_3_gram40 : Tree 12 := .close 37 0x92819841982181302130321032a983969286a295819495a28062a291829198418031982181302130a397839632969286a176a2958194a6937693829395a280629832a291829198418031
private theorem box5620_3_gram40_checked : box5620_3_gram40.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram38_right = true :=
  Tree.checkToFrom_close_eq box5620_3_gram40_run (by decide +kernel)

def box5620_3_gram38 : Tree 12 := .split 28 0x8194816298328291984183969286819481629832829198418194816298328291984181948162983282919841816282918194983282918194 3 9 (-148601057991840) box5620_3_gram39 box5620_3_gram40
private theorem box5620_3_gram38_checked : box5620_3_gram38.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram36_right = true :=
  Tree.checkToFrom_split_eq box5620_3_gram38_run box5620_3_gram38_left_eq box5620_3_gram38_right_eq box5620_3_gram39_checked box5620_3_gram40_checked

def box5620_3_gram36 : Tree 12 := .split 11 0xa29595a2a297a17672a5a1737163a697a39776937293 1 9 (38941188872765) box5620_3_gram37 box5620_3_gram38
private theorem box5620_3_gram36_checked : box5620_3_gram36.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram30_right = true :=
  Tree.checkToFrom_split_eq box5620_3_gram36_run box5620_3_gram36_left_eq box5620_3_gram36_right_eq box5620_3_gram37_checked box5620_3_gram38_checked

def box5620_3_gram30 : Tree 12 := .split 5 0x82638396983282939063 7 9 (-134601616162645) box5620_3_gram31 box5620_3_gram36
private theorem box5620_3_gram30_checked : box5620_3_gram30.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram26_right = true :=
  Tree.checkToFrom_split_eq box5620_3_gram30_run box5620_3_gram30_left_eq box5620_3_gram30_right_eq box5620_3_gram31_checked box5620_3_gram36_checked

def box5620_3_gram26 : Tree 12 := .split 0 0x0 3 9 (-167489247583308) box5620_3_gram27 box5620_3_gram30
private theorem box5620_3_gram26_checked : box5620_3_gram26.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram25_left = true :=
  Tree.checkToFrom_split_eq box5620_3_gram26_run box5620_3_gram26_left_eq box5620_3_gram26_right_eq box5620_3_gram27_checked box5620_3_gram30_checked

private def box5620_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram25_right.bind (run row5620Orientation.signs 7 0x3210218681949821816282918194))).map Grid.toRows)
private def box5620_3_gram41_run0 : Option (Grid 12) := box5620_3_gram41_run0Rows.map Grid.ofRows
private theorem box5620_3_gram41_run0_eq : (box5620_3_gram25_right.bind (run row5620Orientation.signs 7 0x3210218681949821816282918194)) = box5620_3_gram41_run0 := by decide +kernel

private theorem box5620_3_gram41_run : box5620_3_gram25_right.bind (run row5620Orientation.signs 7 0x3210218681949821816282918194) = box5620_3_gram41_run0 :=
  box5620_3_gram41_run0_eq

def box5620_3_gram41 : Tree 12 := .close 7 0x3210218681949821816282918194
private theorem box5620_3_gram41_checked : box5620_3_gram41.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram25_right = true :=
  Tree.checkToFrom_close_eq box5620_3_gram41_run (by decide +kernel)

def box5620_3_gram25 : Tree 12 := .split 2 0x72637693 1 9 (61054112588889) box5620_3_gram26 box5620_3_gram41
private theorem box5620_3_gram25_checked : box5620_3_gram25.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box5620_3_gram25_run box5620_3_gram25_left_eq box5620_3_gram25_right_eq box5620_3_gram26_checked box5620_3_gram41_checked

def box5620_3_gram3 : Tree 12 := .split 1 0x9843 7 9 (-158156286363845) box5620_3_gram4 box5620_3_gram25
private theorem box5620_3_gram3_checked : box5620_3_gram3.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box5620_3_gram3_run box5620_3_gram3_left_eq box5620_3_gram3_right_eq box5620_3_gram4_checked box5620_3_gram25_checked

private def box5620_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram2_right.bind (run row5620Orientation.signs 8 0x321032969286218681949832913282919841932121303210819491848162983291329321213032968293))).map Grid.toRows)
private def box5620_3_gram42_run0 : Option (Grid 12) := box5620_3_gram42_run0Rows.map Grid.ofRows
private theorem box5620_3_gram42_run0_eq : (box5620_3_gram2_right.bind (run row5620Orientation.signs 8 0x321032969286218681949832913282919841932121303210819491848162983291329321213032968293)) = box5620_3_gram42_run0 := by decide +kernel

private def box5620_3_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram42_run0.bind (run row5620Orientation.signs 8 0x3210329692862186819498329132829198419321213032108194))).map Grid.toRows)
private def box5620_3_gram42_run8 : Option (Grid 12) := box5620_3_gram42_run8Rows.map Grid.ofRows
private theorem box5620_3_gram42_run8_eq : (box5620_3_gram42_run0.bind (run row5620Orientation.signs 8 0x3210329692862186819498329132829198419321213032108194)) = box5620_3_gram42_run8 := by decide +kernel

private def box5620_3_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram42_run8.bind (run row5620Orientation.signs 5 0x32103296928621868194))).map Grid.toRows)
private def box5620_3_gram42_run16 : Option (Grid 12) := box5620_3_gram42_run16Rows.map Grid.ofRows
private theorem box5620_3_gram42_run16_eq : (box5620_3_gram42_run8.bind (run row5620Orientation.signs 5 0x32103296928621868194)) = box5620_3_gram42_run16 := by decide +kernel

private theorem box5620_3_gram42_run : box5620_3_gram2_right.bind (run row5620Orientation.signs 21 0x321032969286218681949832913282919841932121303210819491848162983291329321213032968293) = box5620_3_gram42_run16 :=
  run_from_eq row5620Orientation.signs 8 13 0x321032969286218681949832913282919841932121303210819491848162983291329321213032968293 box5620_3_gram42_run0_eq (run_from_eq row5620Orientation.signs 8 5 0x3210329692862186819498329132829198419321213032108194 box5620_3_gram42_run8_eq (box5620_3_gram42_run16_eq))

def box5620_3_gram42 : Tree 12 := .close 21 0x321032969286218681949832913282919841932121303210819491848162983291329321213032968293
private theorem box5620_3_gram42_checked : box5620_3_gram42.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box5620_3_gram42_run (by decide +kernel)

def box5620_3_gram2 : Tree 12 := .split 1 0x9321 3 9 (-129712868400371) box5620_3_gram3 box5620_3_gram42
private theorem box5620_3_gram2_checked : box5620_3_gram2.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box5620_3_gram2_run box5620_3_gram2_left_eq box5620_3_gram2_right_eq box5620_3_gram3_checked box5620_3_gram42_checked

private def box5620_3_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram1_right.bind (run row5620Orientation.signs 5 0x21868194829398329321))).map Grid.toRows)
private def box5620_3_gram43_run0 : Option (Grid 12) := box5620_3_gram43_run0Rows.map Grid.ofRows
private theorem box5620_3_gram43_run0_eq : (box5620_3_gram1_right.bind (run row5620Orientation.signs 5 0x21868194829398329321)) = box5620_3_gram43_run0 := by decide +kernel

private theorem box5620_3_gram43_run : box5620_3_gram1_right.bind (run row5620Orientation.signs 5 0x21868194829398329321) = box5620_3_gram43_run0 :=
  box5620_3_gram43_run0_eq

def box5620_3_gram43 : Tree 12 := .close 5 0x21868194829398329321
private theorem box5620_3_gram43_checked : box5620_3_gram43.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box5620_3_gram43_run (by decide +kernel)

def box5620_3_gram1 : Tree 12 := .split 13 0x6032321021303210326121303210326121303210326121303210 1 9 (105279960021136) box5620_3_gram2 box5620_3_gram43
theorem box5620_3_gram1_checked : box5620_3_gram1.checkToFrom row5620Orientation.signs (fun _ => false) box5620_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box5620_3_gram1_run box5620_3_gram1_left_eq box5620_3_gram1_right_eq box5620_3_gram2_checked box5620_3_gram43_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
