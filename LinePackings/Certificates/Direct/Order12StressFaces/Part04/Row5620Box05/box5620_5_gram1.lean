module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box05.Bounds

/-! # Gram checks for row 5620 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram0_left.bind (run row5620Orientation.signs 8 0x506260323210916221303261321021303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5620_5_gram1_run0 : Option (Grid 12) := box5620_5_gram1_run0Rows.map Grid.ofRows
private theorem box5620_5_gram1_run0_eq : (box5620_5_gram0_left.bind (run row5620Orientation.signs 8 0x506260323210916221303261321021303210326121303210326121303210326121303210)) = box5620_5_gram1_run0 := by decide +kernel

private def box5620_5_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram1_run0.bind (run row5620Orientation.signs 8 0x5062603232109162213032613210213032103261))).map Grid.toRows)
private def box5620_5_gram1_run8 : Option (Grid 12) := box5620_5_gram1_run8Rows.map Grid.ofRows
private theorem box5620_5_gram1_run8_eq : (box5620_5_gram1_run0.bind (run row5620Orientation.signs 8 0x5062603232109162213032613210213032103261)) = box5620_5_gram1_run8 := by decide +kernel

private def box5620_5_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram1_run8.bind (run row5620Orientation.signs 2 0x50626032))).map Grid.toRows)
private def box5620_5_gram1_run16 : Option (Grid 12) := box5620_5_gram1_run16Rows.map Grid.ofRows
private theorem box5620_5_gram1_run16_eq : (box5620_5_gram1_run8.bind (run row5620Orientation.signs 2 0x50626032)) = box5620_5_gram1_run16 := by decide +kernel

private theorem box5620_5_gram1_run : box5620_5_gram0_left.bind (run row5620Orientation.signs 18 0x506260323210916221303261321021303210326121303210326121303210326121303210) = box5620_5_gram1_run16 :=
  run_from_eq row5620Orientation.signs 8 10 0x506260323210916221303261321021303210326121303210326121303210326121303210 box5620_5_gram1_run0_eq (run_from_eq row5620Orientation.signs 8 2 0x5062603232109162213032613210213032103261 box5620_5_gram1_run8_eq (box5620_5_gram1_run16_eq))

private def box5620_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram1_run16 0 0 1 9 (106011237598633) false).map Grid.toRows)
private def box5620_5_gram1_left : Option (Grid 12) := box5620_5_gram1_leftRows.map Grid.ofRows
private theorem box5620_5_gram1_left_eq : splitChild? row5620Orientation.signs box5620_5_gram1_run16 0 0 1 9 (106011237598633) false = box5620_5_gram1_left := by decide +kernel

private def box5620_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram1_run16 0 0 1 9 (106011237598633) true).map Grid.toRows)
private def box5620_5_gram1_right : Option (Grid 12) := box5620_5_gram1_rightRows.map Grid.ofRows
private theorem box5620_5_gram1_right_eq : splitChild? row5620Orientation.signs box5620_5_gram1_run16 0 0 1 9 (106011237598633) true = box5620_5_gram1_right := by decide +kernel

private theorem box5620_5_gram2_run : box5620_5_gram1_left.bind (run row5620Orientation.signs 0 0x0) = box5620_5_gram1_left :=
  run_from_zero row5620Orientation.signs 0 box5620_5_gram1_left

private def box5620_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram1_left 0 0 3 9 (-128408576941585) false).map Grid.toRows)
private def box5620_5_gram2_left : Option (Grid 12) := box5620_5_gram2_leftRows.map Grid.ofRows
private theorem box5620_5_gram2_left_eq : splitChild? row5620Orientation.signs box5620_5_gram1_left 0 0 3 9 (-128408576941585) false = box5620_5_gram2_left := by decide +kernel

private def box5620_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram1_left 0 0 3 9 (-128408576941585) true).map Grid.toRows)
private def box5620_5_gram2_right : Option (Grid 12) := box5620_5_gram2_rightRows.map Grid.ofRows
private theorem box5620_5_gram2_right_eq : splitChild? row5620Orientation.signs box5620_5_gram1_left 0 0 3 9 (-128408576941585) true = box5620_5_gram2_right := by decide +kernel

private def box5620_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram2_left.bind (run row5620Orientation.signs 1 0x9843))).map Grid.toRows)
private def box5620_5_gram3_run0 : Option (Grid 12) := box5620_5_gram3_run0Rows.map Grid.ofRows
private theorem box5620_5_gram3_run0_eq : (box5620_5_gram2_left.bind (run row5620Orientation.signs 1 0x9843)) = box5620_5_gram3_run0 := by decide +kernel

private theorem box5620_5_gram3_run : box5620_5_gram2_left.bind (run row5620Orientation.signs 1 0x9843) = box5620_5_gram3_run0 :=
  box5620_5_gram3_run0_eq

private def box5620_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram3_run0 0 0 7 9 (-159249262494504) false).map Grid.toRows)
private def box5620_5_gram3_left : Option (Grid 12) := box5620_5_gram3_leftRows.map Grid.ofRows
private theorem box5620_5_gram3_left_eq : splitChild? row5620Orientation.signs box5620_5_gram3_run0 0 0 7 9 (-159249262494504) false = box5620_5_gram3_left := by decide +kernel

private def box5620_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram3_run0 0 0 7 9 (-159249262494504) true).map Grid.toRows)
private def box5620_5_gram3_right : Option (Grid 12) := box5620_5_gram3_rightRows.map Grid.ofRows
private theorem box5620_5_gram3_right_eq : splitChild? row5620Orientation.signs box5620_5_gram3_run0 0 0 7 9 (-159249262494504) true = box5620_5_gram3_right := by decide +kernel

private theorem box5620_5_gram4_run : box5620_5_gram3_left.bind (run row5620Orientation.signs 0 0x0) = box5620_5_gram3_left :=
  run_from_zero row5620Orientation.signs 0 box5620_5_gram3_left

private def box5620_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram3_left 0 0 1 9 (62497395918159) false).map Grid.toRows)
private def box5620_5_gram4_left : Option (Grid 12) := box5620_5_gram4_leftRows.map Grid.ofRows
private theorem box5620_5_gram4_left_eq : splitChild? row5620Orientation.signs box5620_5_gram3_left 0 0 1 9 (62497395918159) false = box5620_5_gram4_left := by decide +kernel

private def box5620_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram3_left 0 0 1 9 (62497395918159) true).map Grid.toRows)
private def box5620_5_gram4_right : Option (Grid 12) := box5620_5_gram4_rightRows.map Grid.ofRows
private theorem box5620_5_gram4_right_eq : splitChild? row5620Orientation.signs box5620_5_gram3_left 0 0 1 9 (62497395918159) true = box5620_5_gram4_right := by decide +kernel

private theorem box5620_5_gram5_run : box5620_5_gram4_left.bind (run row5620Orientation.signs 0 0x0) = box5620_5_gram4_left :=
  run_from_zero row5620Orientation.signs 0 box5620_5_gram4_left

private def box5620_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram4_left 0 0 3 9 (-167206537760848) false).map Grid.toRows)
private def box5620_5_gram5_left : Option (Grid 12) := box5620_5_gram5_leftRows.map Grid.ofRows
private theorem box5620_5_gram5_left_eq : splitChild? row5620Orientation.signs box5620_5_gram4_left 0 0 3 9 (-167206537760848) false = box5620_5_gram5_left := by decide +kernel

private def box5620_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram4_left 0 0 3 9 (-167206537760848) true).map Grid.toRows)
private def box5620_5_gram5_right : Option (Grid 12) := box5620_5_gram5_rightRows.map Grid.ofRows
private theorem box5620_5_gram5_right_eq : splitChild? row5620Orientation.signs box5620_5_gram4_left 0 0 3 9 (-167206537760848) true = box5620_5_gram5_right := by decide +kernel

private def box5620_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram5_left.bind (run row5620Orientation.signs 3 0x726376939063))).map Grid.toRows)
private def box5620_5_gram6_run0 : Option (Grid 12) := box5620_5_gram6_run0Rows.map Grid.ofRows
private theorem box5620_5_gram6_run0_eq : (box5620_5_gram5_left.bind (run row5620Orientation.signs 3 0x726376939063)) = box5620_5_gram6_run0 := by decide +kernel

private theorem box5620_5_gram6_run : box5620_5_gram5_left.bind (run row5620Orientation.signs 3 0x726376939063) = box5620_5_gram6_run0 :=
  box5620_5_gram6_run0_eq

private def box5620_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram6_run0 0 0 7 9 (-182626880537307) false).map Grid.toRows)
private def box5620_5_gram6_left : Option (Grid 12) := box5620_5_gram6_leftRows.map Grid.ofRows
private theorem box5620_5_gram6_left_eq : splitChild? row5620Orientation.signs box5620_5_gram6_run0 0 0 7 9 (-182626880537307) false = box5620_5_gram6_left := by decide +kernel

private def box5620_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram6_run0 0 0 7 9 (-182626880537307) true).map Grid.toRows)
private def box5620_5_gram6_right : Option (Grid 12) := box5620_5_gram6_rightRows.map Grid.ofRows
private theorem box5620_5_gram6_right_eq : splitChild? row5620Orientation.signs box5620_5_gram6_run0 0 0 7 9 (-182626880537307) true = box5620_5_gram6_right := by decide +kernel

private theorem box5620_5_gram7_run : box5620_5_gram6_left.bind (run row5620Orientation.signs 0 0x0) = box5620_5_gram6_left :=
  run_from_zero row5620Orientation.signs 0 box5620_5_gram6_left

private def box5620_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram6_left 0 0 1 9 (40740475077922) false).map Grid.toRows)
private def box5620_5_gram7_left : Option (Grid 12) := box5620_5_gram7_leftRows.map Grid.ofRows
private theorem box5620_5_gram7_left_eq : splitChild? row5620Orientation.signs box5620_5_gram6_left 0 0 1 9 (40740475077922) false = box5620_5_gram7_left := by decide +kernel

private def box5620_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram6_left 0 0 1 9 (40740475077922) true).map Grid.toRows)
private def box5620_5_gram7_right : Option (Grid 12) := box5620_5_gram7_rightRows.map Grid.ofRows
private theorem box5620_5_gram7_right_eq : splitChild? row5620Orientation.signs box5620_5_gram6_left 0 0 1 9 (40740475077922) true = box5620_5_gram7_right := by decide +kernel

private def box5620_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram7_left.bind (run row5620Orientation.signs 5 0x90439372729072a99261))).map Grid.toRows)
private def box5620_5_gram8_run0 : Option (Grid 12) := box5620_5_gram8_run0Rows.map Grid.ofRows
private theorem box5620_5_gram8_run0_eq : (box5620_5_gram7_left.bind (run row5620Orientation.signs 5 0x90439372729072a99261)) = box5620_5_gram8_run0 := by decide +kernel

private theorem box5620_5_gram8_run : box5620_5_gram7_left.bind (run row5620Orientation.signs 5 0x90439372729072a99261) = box5620_5_gram8_run0 :=
  box5620_5_gram8_run0_eq

def box5620_5_gram8 : Tree 12 := .close 5 0x90439372729072a99261
private theorem box5620_5_gram8_checked : box5620_5_gram8.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box5620_5_gram8_run (by decide +kernel)

private def box5620_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram7_right.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_5_gram9_run0 : Option (Grid 12) := box5620_5_gram9_run0Rows.map Grid.ofRows
private theorem box5620_5_gram9_run0_eq : (box5620_5_gram7_right.bind (run row5620Orientation.signs 1 0x9031)) = box5620_5_gram9_run0 := by decide +kernel

private theorem box5620_5_gram9_run : box5620_5_gram7_right.bind (run row5620Orientation.signs 1 0x9031) = box5620_5_gram9_run0 :=
  box5620_5_gram9_run0_eq

def box5620_5_gram9 : Tree 12 := .close 1 0x9031
private theorem box5620_5_gram9_checked : box5620_5_gram9.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box5620_5_gram9_run (by decide +kernel)

def box5620_5_gram7 : Tree 12 := .split 0 0x0 1 9 (40740475077922) box5620_5_gram8 box5620_5_gram9
private theorem box5620_5_gram7_checked : box5620_5_gram7.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram6_left = true :=
  Tree.checkToFrom_split_eq box5620_5_gram7_run box5620_5_gram7_left_eq box5620_5_gram7_right_eq box5620_5_gram8_checked box5620_5_gram9_checked

private def box5620_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram6_right.bind (run row5620Orientation.signs 4 0xa193a063a697a397))).map Grid.toRows)
private def box5620_5_gram10_run0 : Option (Grid 12) := box5620_5_gram10_run0Rows.map Grid.ofRows
private theorem box5620_5_gram10_run0_eq : (box5620_5_gram6_right.bind (run row5620Orientation.signs 4 0xa193a063a697a397)) = box5620_5_gram10_run0 := by decide +kernel

private theorem box5620_5_gram10_run : box5620_5_gram6_right.bind (run row5620Orientation.signs 4 0xa193a063a697a397) = box5620_5_gram10_run0 :=
  box5620_5_gram10_run0_eq

private def box5620_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram10_run0 0 0 1 9 (40740475077922) false).map Grid.toRows)
private def box5620_5_gram10_left : Option (Grid 12) := box5620_5_gram10_leftRows.map Grid.ofRows
private theorem box5620_5_gram10_left_eq : splitChild? row5620Orientation.signs box5620_5_gram10_run0 0 0 1 9 (40740475077922) false = box5620_5_gram10_left := by decide +kernel

private def box5620_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram10_run0 0 0 1 9 (40740475077922) true).map Grid.toRows)
private def box5620_5_gram10_right : Option (Grid 12) := box5620_5_gram10_rightRows.map Grid.ofRows
private theorem box5620_5_gram10_right_eq : splitChild? row5620Orientation.signs box5620_5_gram10_run0 0 0 1 9 (40740475077922) true = box5620_5_gram10_right := by decide +kernel

private def box5620_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram10_left.bind (run row5620Orientation.signs 8 0x90a550a2a291952151a0a1902190a097a092907272a951a992619031))).map Grid.toRows)
private def box5620_5_gram11_run0 : Option (Grid 12) := box5620_5_gram11_run0Rows.map Grid.ofRows
private theorem box5620_5_gram11_run0_eq : (box5620_5_gram10_left.bind (run row5620Orientation.signs 8 0x90a550a2a291952151a0a1902190a097a092907272a951a992619031)) = box5620_5_gram11_run0 := by decide +kernel

private def box5620_5_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram11_run0.bind (run row5620Orientation.signs 6 0x90a550a2a291952151a0a190))).map Grid.toRows)
private def box5620_5_gram11_run8 : Option (Grid 12) := box5620_5_gram11_run8Rows.map Grid.ofRows
private theorem box5620_5_gram11_run8_eq : (box5620_5_gram11_run0.bind (run row5620Orientation.signs 6 0x90a550a2a291952151a0a190)) = box5620_5_gram11_run8 := by decide +kernel

private theorem box5620_5_gram11_run : box5620_5_gram10_left.bind (run row5620Orientation.signs 14 0x90a550a2a291952151a0a1902190a097a092907272a951a992619031) = box5620_5_gram11_run8 :=
  run_from_eq row5620Orientation.signs 8 6 0x90a550a2a291952151a0a1902190a097a092907272a951a992619031 box5620_5_gram11_run0_eq (box5620_5_gram11_run8_eq)

def box5620_5_gram11 : Tree 12 := .close 14 0x90a550a2a291952151a0a1902190a097a092907272a951a992619031
private theorem box5620_5_gram11_checked : box5620_5_gram11.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box5620_5_gram11_run (by decide +kernel)

private def box5620_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram10_right.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_5_gram12_run0 : Option (Grid 12) := box5620_5_gram12_run0Rows.map Grid.ofRows
private theorem box5620_5_gram12_run0_eq : (box5620_5_gram10_right.bind (run row5620Orientation.signs 1 0x9031)) = box5620_5_gram12_run0 := by decide +kernel

private theorem box5620_5_gram12_run : box5620_5_gram10_right.bind (run row5620Orientation.signs 1 0x9031) = box5620_5_gram12_run0 :=
  box5620_5_gram12_run0_eq

def box5620_5_gram12 : Tree 12 := .close 1 0x9031
private theorem box5620_5_gram12_checked : box5620_5_gram12.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box5620_5_gram12_run (by decide +kernel)

def box5620_5_gram10 : Tree 12 := .split 4 0xa193a063a697a397 1 9 (40740475077922) box5620_5_gram11 box5620_5_gram12
private theorem box5620_5_gram10_checked : box5620_5_gram10.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box5620_5_gram10_run box5620_5_gram10_left_eq box5620_5_gram10_right_eq box5620_5_gram11_checked box5620_5_gram12_checked

def box5620_5_gram6 : Tree 12 := .split 3 0x726376939063 7 9 (-182626880537307) box5620_5_gram7 box5620_5_gram10
private theorem box5620_5_gram6_checked : box5620_5_gram6.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram5_left = true :=
  Tree.checkToFrom_split_eq box5620_5_gram6_run box5620_5_gram6_left_eq box5620_5_gram6_right_eq box5620_5_gram7_checked box5620_5_gram10_checked

private def box5620_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram5_right.bind (run row5620Orientation.signs 2 0x72637693))).map Grid.toRows)
private def box5620_5_gram13_run0 : Option (Grid 12) := box5620_5_gram13_run0Rows.map Grid.ofRows
private theorem box5620_5_gram13_run0_eq : (box5620_5_gram5_right.bind (run row5620Orientation.signs 2 0x72637693)) = box5620_5_gram13_run0 := by decide +kernel

private theorem box5620_5_gram13_run : box5620_5_gram5_right.bind (run row5620Orientation.signs 2 0x72637693) = box5620_5_gram13_run0 :=
  box5620_5_gram13_run0_eq

private def box5620_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram13_run0 0 0 7 9 (-182626880537307) false).map Grid.toRows)
private def box5620_5_gram13_left : Option (Grid 12) := box5620_5_gram13_leftRows.map Grid.ofRows
private theorem box5620_5_gram13_left_eq : splitChild? row5620Orientation.signs box5620_5_gram13_run0 0 0 7 9 (-182626880537307) false = box5620_5_gram13_left := by decide +kernel

private def box5620_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram13_run0 0 0 7 9 (-182626880537307) true).map Grid.toRows)
private def box5620_5_gram13_right : Option (Grid 12) := box5620_5_gram13_rightRows.map Grid.ofRows
private theorem box5620_5_gram13_right_eq : splitChild? row5620Orientation.signs box5620_5_gram13_run0 0 0 7 9 (-182626880537307) true = box5620_5_gram13_right := by decide +kernel

private def box5620_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram13_left.bind (run row5620Orientation.signs 2 0xa293a397))).map Grid.toRows)
private def box5620_5_gram14_run0 : Option (Grid 12) := box5620_5_gram14_run0Rows.map Grid.ofRows
private theorem box5620_5_gram14_run0_eq : (box5620_5_gram13_left.bind (run row5620Orientation.signs 2 0xa293a397)) = box5620_5_gram14_run0 := by decide +kernel

private theorem box5620_5_gram14_run : box5620_5_gram13_left.bind (run row5620Orientation.signs 2 0xa293a397) = box5620_5_gram14_run0 :=
  box5620_5_gram14_run0_eq

private def box5620_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram14_run0 0 0 1 9 (40740475077922) false).map Grid.toRows)
private def box5620_5_gram14_left : Option (Grid 12) := box5620_5_gram14_leftRows.map Grid.ofRows
private theorem box5620_5_gram14_left_eq : splitChild? row5620Orientation.signs box5620_5_gram14_run0 0 0 1 9 (40740475077922) false = box5620_5_gram14_left := by decide +kernel

private def box5620_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram14_run0 0 0 1 9 (40740475077922) true).map Grid.toRows)
private def box5620_5_gram14_right : Option (Grid 12) := box5620_5_gram14_rightRows.map Grid.ofRows
private theorem box5620_5_gram14_right_eq : splitChild? row5620Orientation.signs box5620_5_gram14_run0 0 0 1 9 (40740475077922) true = box5620_5_gram14_right := by decide +kernel

private def box5620_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram14_left.bind (run row5620Orientation.signs 8 0x72313210719321937143749271929372429172a9a295729395a243919261))).map Grid.toRows)
private def box5620_5_gram15_run0 : Option (Grid 12) := box5620_5_gram15_run0Rows.map Grid.ofRows
private theorem box5620_5_gram15_run0_eq : (box5620_5_gram14_left.bind (run row5620Orientation.signs 8 0x72313210719321937143749271929372429172a9a295729395a243919261)) = box5620_5_gram15_run0 := by decide +kernel

private def box5620_5_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram15_run0.bind (run row5620Orientation.signs 7 0x7231321071932193714374927192))).map Grid.toRows)
private def box5620_5_gram15_run8 : Option (Grid 12) := box5620_5_gram15_run8Rows.map Grid.ofRows
private theorem box5620_5_gram15_run8_eq : (box5620_5_gram15_run0.bind (run row5620Orientation.signs 7 0x7231321071932193714374927192)) = box5620_5_gram15_run8 := by decide +kernel

private theorem box5620_5_gram15_run : box5620_5_gram14_left.bind (run row5620Orientation.signs 15 0x72313210719321937143749271929372429172a9a295729395a243919261) = box5620_5_gram15_run8 :=
  run_from_eq row5620Orientation.signs 8 7 0x72313210719321937143749271929372429172a9a295729395a243919261 box5620_5_gram15_run0_eq (box5620_5_gram15_run8_eq)

def box5620_5_gram15 : Tree 12 := .close 15 0x72313210719321937143749271929372429172a9a295729395a243919261
private theorem box5620_5_gram15_checked : box5620_5_gram15.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram14_left = true :=
  Tree.checkToFrom_close_eq box5620_5_gram15_run (by decide +kernel)

private def box5620_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram14_right.bind (run row5620Orientation.signs 6 0x816282918194983282918194))).map Grid.toRows)
private def box5620_5_gram16_run0 : Option (Grid 12) := box5620_5_gram16_run0Rows.map Grid.ofRows
private theorem box5620_5_gram16_run0_eq : (box5620_5_gram14_right.bind (run row5620Orientation.signs 6 0x816282918194983282918194)) = box5620_5_gram16_run0 := by decide +kernel

private theorem box5620_5_gram16_run : box5620_5_gram14_right.bind (run row5620Orientation.signs 6 0x816282918194983282918194) = box5620_5_gram16_run0 :=
  box5620_5_gram16_run0_eq

private def box5620_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram16_run0 0 0 3 9 (-147807557351217) false).map Grid.toRows)
private def box5620_5_gram16_left : Option (Grid 12) := box5620_5_gram16_leftRows.map Grid.ofRows
private theorem box5620_5_gram16_left_eq : splitChild? row5620Orientation.signs box5620_5_gram16_run0 0 0 3 9 (-147807557351217) false = box5620_5_gram16_left := by decide +kernel

private def box5620_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram16_run0 0 0 3 9 (-147807557351217) true).map Grid.toRows)
private def box5620_5_gram16_right : Option (Grid 12) := box5620_5_gram16_rightRows.map Grid.ofRows
private theorem box5620_5_gram16_right_eq : splitChild? row5620Orientation.signs box5620_5_gram16_run0 0 0 3 9 (-147807557351217) true = box5620_5_gram16_right := by decide +kernel

private def box5620_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram16_left.bind (run row5620Orientation.signs 8 0x716271322130321072a932a9a2979286a29521947293428395a28291326198414290219081304210321072a9a295a2934083804395a28062829140919261803121908396819476939063984343919031))).map Grid.toRows)
private def box5620_5_gram17_run0 : Option (Grid 12) := box5620_5_gram17_run0Rows.map Grid.ofRows
private theorem box5620_5_gram17_run0_eq : (box5620_5_gram16_left.bind (run row5620Orientation.signs 8 0x716271322130321072a932a9a2979286a29521947293428395a28291326198414290219081304210321072a9a295a2934083804395a28062829140919261803121908396819476939063984343919031)) = box5620_5_gram17_run0 := by decide +kernel

private def box5620_5_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram17_run0.bind (run row5620Orientation.signs 8 0x716271322130321072a932a9a2979286a29521947293428395a28291326198414290219081304210321072a9a295a2934083804395a280628291409192618031))).map Grid.toRows)
private def box5620_5_gram17_run8 : Option (Grid 12) := box5620_5_gram17_run8Rows.map Grid.ofRows
private theorem box5620_5_gram17_run8_eq : (box5620_5_gram17_run0.bind (run row5620Orientation.signs 8 0x716271322130321072a932a9a2979286a29521947293428395a28291326198414290219081304210321072a9a295a2934083804395a280628291409192618031)) = box5620_5_gram17_run8 := by decide +kernel

private def box5620_5_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram17_run8.bind (run row5620Orientation.signs 8 0x716271322130321072a932a9a2979286a29521947293428395a28291326198414290219081304210321072a9a295a293))).map Grid.toRows)
private def box5620_5_gram17_run16 : Option (Grid 12) := box5620_5_gram17_run16Rows.map Grid.ofRows
private theorem box5620_5_gram17_run16_eq : (box5620_5_gram17_run8.bind (run row5620Orientation.signs 8 0x716271322130321072a932a9a2979286a29521947293428395a28291326198414290219081304210321072a9a295a293)) = box5620_5_gram17_run16 := by decide +kernel

private def box5620_5_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram17_run16.bind (run row5620Orientation.signs 8 0x716271322130321072a932a9a2979286a29521947293428395a2829132619841))).map Grid.toRows)
private def box5620_5_gram17_run24 : Option (Grid 12) := box5620_5_gram17_run24Rows.map Grid.ofRows
private theorem box5620_5_gram17_run24_eq : (box5620_5_gram17_run16.bind (run row5620Orientation.signs 8 0x716271322130321072a932a9a2979286a29521947293428395a2829132619841)) = box5620_5_gram17_run24 := by decide +kernel

private def box5620_5_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram17_run24.bind (run row5620Orientation.signs 8 0x716271322130321072a932a9a2979286))).map Grid.toRows)
private def box5620_5_gram17_run32 : Option (Grid 12) := box5620_5_gram17_run32Rows.map Grid.ofRows
private theorem box5620_5_gram17_run32_eq : (box5620_5_gram17_run24.bind (run row5620Orientation.signs 8 0x716271322130321072a932a9a2979286)) = box5620_5_gram17_run32 := by decide +kernel

private theorem box5620_5_gram17_run : box5620_5_gram16_left.bind (run row5620Orientation.signs 40 0x716271322130321072a932a9a2979286a29521947293428395a28291326198414290219081304210321072a9a295a2934083804395a28062829140919261803121908396819476939063984343919031) = box5620_5_gram17_run32 :=
  run_from_eq row5620Orientation.signs 8 32 0x716271322130321072a932a9a2979286a29521947293428395a28291326198414290219081304210321072a9a295a2934083804395a28062829140919261803121908396819476939063984343919031 box5620_5_gram17_run0_eq (run_from_eq row5620Orientation.signs 8 24 0x716271322130321072a932a9a2979286a29521947293428395a28291326198414290219081304210321072a9a295a2934083804395a280628291409192618031 box5620_5_gram17_run8_eq (run_from_eq row5620Orientation.signs 8 16 0x716271322130321072a932a9a2979286a29521947293428395a28291326198414290219081304210321072a9a295a293 box5620_5_gram17_run16_eq (run_from_eq row5620Orientation.signs 8 8 0x716271322130321072a932a9a2979286a29521947293428395a2829132619841 box5620_5_gram17_run24_eq (box5620_5_gram17_run32_eq))))

def box5620_5_gram17 : Tree 12 := .close 40 0x716271322130321072a932a9a2979286a29521947293428395a28291326198414290219081304210321072a9a295a2934083804395a28062829140919261803121908396819476939063984343919031
private theorem box5620_5_gram17_checked : box5620_5_gram17.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box5620_5_gram17_run (by decide +kernel)

private def box5620_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram16_right.bind (run row5620Orientation.signs 8 0x91727132928132818261984181302130321072a932a983969286a2958194a29395a28062983282919261984180318130213032103296a2958194a293729395a2806298328291926180312130a397839632968194a2939832))).map Grid.toRows)
private def box5620_5_gram18_run0 : Option (Grid 12) := box5620_5_gram18_run0Rows.map Grid.ofRows
private theorem box5620_5_gram18_run0_eq : (box5620_5_gram16_right.bind (run row5620Orientation.signs 8 0x91727132928132818261984181302130321072a932a983969286a2958194a29395a28062983282919261984180318130213032103296a2958194a293729395a2806298328291926180312130a397839632968194a2939832)) = box5620_5_gram18_run0 := by decide +kernel

private def box5620_5_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram18_run0.bind (run row5620Orientation.signs 8 0x91727132928132818261984181302130321072a932a983969286a2958194a29395a28062983282919261984180318130213032103296a2958194a293729395a28062983282919261))).map Grid.toRows)
private def box5620_5_gram18_run8 : Option (Grid 12) := box5620_5_gram18_run8Rows.map Grid.ofRows
private theorem box5620_5_gram18_run8_eq : (box5620_5_gram18_run0.bind (run row5620Orientation.signs 8 0x91727132928132818261984181302130321072a932a983969286a2958194a29395a28062983282919261984180318130213032103296a2958194a293729395a28062983282919261)) = box5620_5_gram18_run8 := by decide +kernel

private def box5620_5_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram18_run8.bind (run row5620Orientation.signs 8 0x91727132928132818261984181302130321072a932a983969286a2958194a29395a28062983282919261984180318130213032103296a295))).map Grid.toRows)
private def box5620_5_gram18_run16 : Option (Grid 12) := box5620_5_gram18_run16Rows.map Grid.ofRows
private theorem box5620_5_gram18_run16_eq : (box5620_5_gram18_run8.bind (run row5620Orientation.signs 8 0x91727132928132818261984181302130321072a932a983969286a2958194a29395a28062983282919261984180318130213032103296a295)) = box5620_5_gram18_run16 := by decide +kernel

private def box5620_5_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram18_run16.bind (run row5620Orientation.signs 8 0x91727132928132818261984181302130321072a932a983969286a2958194a29395a2806298328291))).map Grid.toRows)
private def box5620_5_gram18_run24 : Option (Grid 12) := box5620_5_gram18_run24Rows.map Grid.ofRows
private theorem box5620_5_gram18_run24_eq : (box5620_5_gram18_run16.bind (run row5620Orientation.signs 8 0x91727132928132818261984181302130321072a932a983969286a2958194a29395a2806298328291)) = box5620_5_gram18_run24 := by decide +kernel

private def box5620_5_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram18_run24.bind (run row5620Orientation.signs 8 0x91727132928132818261984181302130321072a932a98396))).map Grid.toRows)
private def box5620_5_gram18_run32 : Option (Grid 12) := box5620_5_gram18_run32Rows.map Grid.ofRows
private theorem box5620_5_gram18_run32_eq : (box5620_5_gram18_run24.bind (run row5620Orientation.signs 8 0x91727132928132818261984181302130321072a932a98396)) = box5620_5_gram18_run32 := by decide +kernel

private def box5620_5_gram18_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram18_run32.bind (run row5620Orientation.signs 4 0x9172713292813281))).map Grid.toRows)
private def box5620_5_gram18_run40 : Option (Grid 12) := box5620_5_gram18_run40Rows.map Grid.ofRows
private theorem box5620_5_gram18_run40_eq : (box5620_5_gram18_run32.bind (run row5620Orientation.signs 4 0x9172713292813281)) = box5620_5_gram18_run40 := by decide +kernel

private theorem box5620_5_gram18_run : box5620_5_gram16_right.bind (run row5620Orientation.signs 44 0x91727132928132818261984181302130321072a932a983969286a2958194a29395a28062983282919261984180318130213032103296a2958194a293729395a2806298328291926180312130a397839632968194a2939832) = box5620_5_gram18_run40 :=
  run_from_eq row5620Orientation.signs 8 36 0x91727132928132818261984181302130321072a932a983969286a2958194a29395a28062983282919261984180318130213032103296a2958194a293729395a2806298328291926180312130a397839632968194a2939832 box5620_5_gram18_run0_eq (run_from_eq row5620Orientation.signs 8 28 0x91727132928132818261984181302130321072a932a983969286a2958194a29395a28062983282919261984180318130213032103296a2958194a293729395a28062983282919261 box5620_5_gram18_run8_eq (run_from_eq row5620Orientation.signs 8 20 0x91727132928132818261984181302130321072a932a983969286a2958194a29395a28062983282919261984180318130213032103296a295 box5620_5_gram18_run16_eq (run_from_eq row5620Orientation.signs 8 12 0x91727132928132818261984181302130321072a932a983969286a2958194a29395a2806298328291 box5620_5_gram18_run24_eq (run_from_eq row5620Orientation.signs 8 4 0x91727132928132818261984181302130321072a932a98396 box5620_5_gram18_run32_eq (box5620_5_gram18_run40_eq)))))

def box5620_5_gram18 : Tree 12 := .close 44 0x91727132928132818261984181302130321072a932a983969286a2958194a29395a28062983282919261984180318130213032103296a2958194a293729395a2806298328291926180312130a397839632968194a2939832
private theorem box5620_5_gram18_checked : box5620_5_gram18.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box5620_5_gram18_run (by decide +kernel)

def box5620_5_gram16 : Tree 12 := .split 6 0x816282918194983282918194 3 9 (-147807557351217) box5620_5_gram17 box5620_5_gram18
private theorem box5620_5_gram16_checked : box5620_5_gram16.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram14_right = true :=
  Tree.checkToFrom_split_eq box5620_5_gram16_run box5620_5_gram16_left_eq box5620_5_gram16_right_eq box5620_5_gram17_checked box5620_5_gram18_checked

def box5620_5_gram14 : Tree 12 := .split 2 0xa293a397 1 9 (40740475077922) box5620_5_gram15 box5620_5_gram16
private theorem box5620_5_gram14_checked : box5620_5_gram14.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram13_left = true :=
  Tree.checkToFrom_split_eq box5620_5_gram14_run box5620_5_gram14_left_eq box5620_5_gram14_right_eq box5620_5_gram15_checked box5620_5_gram16_checked

private def box5620_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram13_right.bind (run row5620Orientation.signs 1 0xa397))).map Grid.toRows)
private def box5620_5_gram19_run0 : Option (Grid 12) := box5620_5_gram19_run0Rows.map Grid.ofRows
private theorem box5620_5_gram19_run0_eq : (box5620_5_gram13_right.bind (run row5620Orientation.signs 1 0xa397)) = box5620_5_gram19_run0 := by decide +kernel

private theorem box5620_5_gram19_run : box5620_5_gram13_right.bind (run row5620Orientation.signs 1 0xa397) = box5620_5_gram19_run0 :=
  box5620_5_gram19_run0_eq

private def box5620_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram19_run0 0 0 1 9 (40740475077922) false).map Grid.toRows)
private def box5620_5_gram19_left : Option (Grid 12) := box5620_5_gram19_leftRows.map Grid.ofRows
private theorem box5620_5_gram19_left_eq : splitChild? row5620Orientation.signs box5620_5_gram19_run0 0 0 1 9 (40740475077922) false = box5620_5_gram19_left := by decide +kernel

private def box5620_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram19_run0 0 0 1 9 (40740475077922) true).map Grid.toRows)
private def box5620_5_gram19_right : Option (Grid 12) := box5620_5_gram19_rightRows.map Grid.ofRows
private theorem box5620_5_gram19_right_eq : splitChild? row5620Orientation.signs box5620_5_gram19_run0 0 0 1 9 (40740475077922) true = box5620_5_gram19_right := by decide +kernel

private def box5620_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram19_left.bind (run row5620Orientation.signs 8 0x71327231321072a9a29595a2719292612130a297329772a972939261))).map Grid.toRows)
private def box5620_5_gram20_run0 : Option (Grid 12) := box5620_5_gram20_run0Rows.map Grid.ofRows
private theorem box5620_5_gram20_run0_eq : (box5620_5_gram19_left.bind (run row5620Orientation.signs 8 0x71327231321072a9a29595a2719292612130a297329772a972939261)) = box5620_5_gram20_run0 := by decide +kernel

private def box5620_5_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram20_run0.bind (run row5620Orientation.signs 6 0x71327231321072a9a29595a2))).map Grid.toRows)
private def box5620_5_gram20_run8 : Option (Grid 12) := box5620_5_gram20_run8Rows.map Grid.ofRows
private theorem box5620_5_gram20_run8_eq : (box5620_5_gram20_run0.bind (run row5620Orientation.signs 6 0x71327231321072a9a29595a2)) = box5620_5_gram20_run8 := by decide +kernel

private theorem box5620_5_gram20_run : box5620_5_gram19_left.bind (run row5620Orientation.signs 14 0x71327231321072a9a29595a2719292612130a297329772a972939261) = box5620_5_gram20_run8 :=
  run_from_eq row5620Orientation.signs 8 6 0x71327231321072a9a29595a2719292612130a297329772a972939261 box5620_5_gram20_run0_eq (box5620_5_gram20_run8_eq)

def box5620_5_gram20 : Tree 12 := .close 14 0x71327231321072a9a29595a2719292612130a297329772a972939261
private theorem box5620_5_gram20_checked : box5620_5_gram20.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram19_left = true :=
  Tree.checkToFrom_close_eq box5620_5_gram20_run (by decide +kernel)

private def box5620_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram19_right.bind (run row5620Orientation.signs 8 0x81628291819498328291403181944391))).map Grid.toRows)
private def box5620_5_gram21_run0 : Option (Grid 12) := box5620_5_gram21_run0Rows.map Grid.ofRows
private theorem box5620_5_gram21_run0_eq : (box5620_5_gram19_right.bind (run row5620Orientation.signs 8 0x81628291819498328291403181944391)) = box5620_5_gram21_run0 := by decide +kernel

private theorem box5620_5_gram21_run : box5620_5_gram19_right.bind (run row5620Orientation.signs 8 0x81628291819498328291403181944391) = box5620_5_gram21_run0 :=
  box5620_5_gram21_run0_eq

private def box5620_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram21_run0 0 0 3 9 (-147807557351217) false).map Grid.toRows)
private def box5620_5_gram21_left : Option (Grid 12) := box5620_5_gram21_leftRows.map Grid.ofRows
private theorem box5620_5_gram21_left_eq : splitChild? row5620Orientation.signs box5620_5_gram21_run0 0 0 3 9 (-147807557351217) false = box5620_5_gram21_left := by decide +kernel

private def box5620_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram21_run0 0 0 3 9 (-147807557351217) true).map Grid.toRows)
private def box5620_5_gram21_right : Option (Grid 12) := box5620_5_gram21_rightRows.map Grid.ofRows
private theorem box5620_5_gram21_right_eq : splitChild? row5620Orientation.signs box5620_5_gram21_run0 0 0 3 9 (-147807557351217) true = box5620_5_gram21_right := by decide +kernel

private def box5620_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram21_left.bind (run row5620Orientation.signs 8 0x9372321072a992868291984181308043806282914091803121908396819472939063984343919031))).map Grid.toRows)
private def box5620_5_gram22_run0 : Option (Grid 12) := box5620_5_gram22_run0Rows.map Grid.ofRows
private theorem box5620_5_gram22_run0_eq : (box5620_5_gram21_left.bind (run row5620Orientation.signs 8 0x9372321072a992868291984181308043806282914091803121908396819472939063984343919031)) = box5620_5_gram22_run0 := by decide +kernel

private def box5620_5_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram22_run0.bind (run row5620Orientation.signs 8 0x9372321072a9928682919841813080438062829140918031))).map Grid.toRows)
private def box5620_5_gram22_run8 : Option (Grid 12) := box5620_5_gram22_run8Rows.map Grid.ofRows
private theorem box5620_5_gram22_run8_eq : (box5620_5_gram22_run0.bind (run row5620Orientation.signs 8 0x9372321072a9928682919841813080438062829140918031)) = box5620_5_gram22_run8 := by decide +kernel

private def box5620_5_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram22_run8.bind (run row5620Orientation.signs 4 0x9372321072a99286))).map Grid.toRows)
private def box5620_5_gram22_run16 : Option (Grid 12) := box5620_5_gram22_run16Rows.map Grid.ofRows
private theorem box5620_5_gram22_run16_eq : (box5620_5_gram22_run8.bind (run row5620Orientation.signs 4 0x9372321072a99286)) = box5620_5_gram22_run16 := by decide +kernel

private theorem box5620_5_gram22_run : box5620_5_gram21_left.bind (run row5620Orientation.signs 20 0x9372321072a992868291984181308043806282914091803121908396819472939063984343919031) = box5620_5_gram22_run16 :=
  run_from_eq row5620Orientation.signs 8 12 0x9372321072a992868291984181308043806282914091803121908396819472939063984343919031 box5620_5_gram22_run0_eq (run_from_eq row5620Orientation.signs 8 4 0x9372321072a9928682919841813080438062829140918031 box5620_5_gram22_run8_eq (box5620_5_gram22_run16_eq))

def box5620_5_gram22 : Tree 12 := .close 20 0x9372321072a992868291984181308043806282914091803121908396819472939063984343919031
private theorem box5620_5_gram22_checked : box5620_5_gram22.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram21_left = true :=
  Tree.checkToFrom_close_eq box5620_5_gram22_run (by decide +kernel)

private def box5620_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram21_right.bind (run row5620Orientation.signs 8 0x2194928442834291438198419821423081302130321032a983969286a2958194408395a28062983282919841429081302130321083963296a2958194a293906395a2806298328291926180312130a397839632968194a2939832))).map Grid.toRows)
private def box5620_5_gram23_run0 : Option (Grid 12) := box5620_5_gram23_run0Rows.map Grid.ofRows
private theorem box5620_5_gram23_run0_eq : (box5620_5_gram21_right.bind (run row5620Orientation.signs 8 0x2194928442834291438198419821423081302130321032a983969286a2958194408395a28062983282919841429081302130321083963296a2958194a293906395a2806298328291926180312130a397839632968194a2939832)) = box5620_5_gram23_run0 := by decide +kernel

private def box5620_5_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram23_run0.bind (run row5620Orientation.signs 8 0x2194928442834291438198419821423081302130321032a983969286a2958194408395a28062983282919841429081302130321083963296a2958194a293906395a28062983282919261))).map Grid.toRows)
private def box5620_5_gram23_run8 : Option (Grid 12) := box5620_5_gram23_run8Rows.map Grid.ofRows
private theorem box5620_5_gram23_run8_eq : (box5620_5_gram23_run0.bind (run row5620Orientation.signs 8 0x2194928442834291438198419821423081302130321032a983969286a2958194408395a28062983282919841429081302130321083963296a2958194a293906395a28062983282919261)) = box5620_5_gram23_run8 := by decide +kernel

private def box5620_5_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram23_run8.bind (run row5620Orientation.signs 8 0x2194928442834291438198419821423081302130321032a983969286a2958194408395a28062983282919841429081302130321083963296a295))).map Grid.toRows)
private def box5620_5_gram23_run16 : Option (Grid 12) := box5620_5_gram23_run16Rows.map Grid.ofRows
private theorem box5620_5_gram23_run16_eq : (box5620_5_gram23_run8.bind (run row5620Orientation.signs 8 0x2194928442834291438198419821423081302130321032a983969286a2958194408395a28062983282919841429081302130321083963296a295)) = box5620_5_gram23_run16 := by decide +kernel

private def box5620_5_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram23_run16.bind (run row5620Orientation.signs 8 0x2194928442834291438198419821423081302130321032a983969286a2958194408395a2806298328291))).map Grid.toRows)
private def box5620_5_gram23_run24 : Option (Grid 12) := box5620_5_gram23_run24Rows.map Grid.ofRows
private theorem box5620_5_gram23_run24_eq : (box5620_5_gram23_run16.bind (run row5620Orientation.signs 8 0x2194928442834291438198419821423081302130321032a983969286a2958194408395a2806298328291)) = box5620_5_gram23_run24 := by decide +kernel

private def box5620_5_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram23_run24.bind (run row5620Orientation.signs 8 0x2194928442834291438198419821423081302130321032a98396))).map Grid.toRows)
private def box5620_5_gram23_run32 : Option (Grid 12) := box5620_5_gram23_run32Rows.map Grid.ofRows
private theorem box5620_5_gram23_run32_eq : (box5620_5_gram23_run24.bind (run row5620Orientation.signs 8 0x2194928442834291438198419821423081302130321032a98396)) = box5620_5_gram23_run32 := by decide +kernel

private def box5620_5_gram23_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram23_run32.bind (run row5620Orientation.signs 5 0x21949284428342914381))).map Grid.toRows)
private def box5620_5_gram23_run40 : Option (Grid 12) := box5620_5_gram23_run40Rows.map Grid.ofRows
private theorem box5620_5_gram23_run40_eq : (box5620_5_gram23_run32.bind (run row5620Orientation.signs 5 0x21949284428342914381)) = box5620_5_gram23_run40 := by decide +kernel

private theorem box5620_5_gram23_run : box5620_5_gram21_right.bind (run row5620Orientation.signs 45 0x2194928442834291438198419821423081302130321032a983969286a2958194408395a28062983282919841429081302130321083963296a2958194a293906395a2806298328291926180312130a397839632968194a2939832) = box5620_5_gram23_run40 :=
  run_from_eq row5620Orientation.signs 8 37 0x2194928442834291438198419821423081302130321032a983969286a2958194408395a28062983282919841429081302130321083963296a2958194a293906395a2806298328291926180312130a397839632968194a2939832 box5620_5_gram23_run0_eq (run_from_eq row5620Orientation.signs 8 29 0x2194928442834291438198419821423081302130321032a983969286a2958194408395a28062983282919841429081302130321083963296a2958194a293906395a28062983282919261 box5620_5_gram23_run8_eq (run_from_eq row5620Orientation.signs 8 21 0x2194928442834291438198419821423081302130321032a983969286a2958194408395a28062983282919841429081302130321083963296a295 box5620_5_gram23_run16_eq (run_from_eq row5620Orientation.signs 8 13 0x2194928442834291438198419821423081302130321032a983969286a2958194408395a2806298328291 box5620_5_gram23_run24_eq (run_from_eq row5620Orientation.signs 8 5 0x2194928442834291438198419821423081302130321032a98396 box5620_5_gram23_run32_eq (box5620_5_gram23_run40_eq)))))

def box5620_5_gram23 : Tree 12 := .close 45 0x2194928442834291438198419821423081302130321032a983969286a2958194408395a28062983282919841429081302130321083963296a2958194a293906395a2806298328291926180312130a397839632968194a2939832
private theorem box5620_5_gram23_checked : box5620_5_gram23.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram21_right = true :=
  Tree.checkToFrom_close_eq box5620_5_gram23_run (by decide +kernel)

def box5620_5_gram21 : Tree 12 := .split 8 0x81628291819498328291403181944391 3 9 (-147807557351217) box5620_5_gram22 box5620_5_gram23
private theorem box5620_5_gram21_checked : box5620_5_gram21.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram19_right = true :=
  Tree.checkToFrom_split_eq box5620_5_gram21_run box5620_5_gram21_left_eq box5620_5_gram21_right_eq box5620_5_gram22_checked box5620_5_gram23_checked

def box5620_5_gram19 : Tree 12 := .split 1 0xa397 1 9 (40740475077922) box5620_5_gram20 box5620_5_gram21
private theorem box5620_5_gram19_checked : box5620_5_gram19.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram13_right = true :=
  Tree.checkToFrom_split_eq box5620_5_gram19_run box5620_5_gram19_left_eq box5620_5_gram19_right_eq box5620_5_gram20_checked box5620_5_gram21_checked

def box5620_5_gram13 : Tree 12 := .split 2 0x72637693 7 9 (-182626880537307) box5620_5_gram14 box5620_5_gram19
private theorem box5620_5_gram13_checked : box5620_5_gram13.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box5620_5_gram13_run box5620_5_gram13_left_eq box5620_5_gram13_right_eq box5620_5_gram14_checked box5620_5_gram19_checked

def box5620_5_gram5 : Tree 12 := .split 0 0x0 3 9 (-167206537760848) box5620_5_gram6 box5620_5_gram13
private theorem box5620_5_gram5_checked : box5620_5_gram5.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box5620_5_gram5_run box5620_5_gram5_left_eq box5620_5_gram5_right_eq box5620_5_gram6_checked box5620_5_gram13_checked

private def box5620_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram4_right.bind (run row5620Orientation.signs 7 0x3120218681949821816282918194))).map Grid.toRows)
private def box5620_5_gram24_run0 : Option (Grid 12) := box5620_5_gram24_run0Rows.map Grid.ofRows
private theorem box5620_5_gram24_run0_eq : (box5620_5_gram4_right.bind (run row5620Orientation.signs 7 0x3120218681949821816282918194)) = box5620_5_gram24_run0 := by decide +kernel

private theorem box5620_5_gram24_run : box5620_5_gram4_right.bind (run row5620Orientation.signs 7 0x3120218681949821816282918194) = box5620_5_gram24_run0 :=
  box5620_5_gram24_run0_eq

def box5620_5_gram24 : Tree 12 := .close 7 0x3120218681949821816282918194
private theorem box5620_5_gram24_checked : box5620_5_gram24.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box5620_5_gram24_run (by decide +kernel)

def box5620_5_gram4 : Tree 12 := .split 0 0x0 1 9 (62497395918159) box5620_5_gram5 box5620_5_gram24
private theorem box5620_5_gram4_checked : box5620_5_gram4.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box5620_5_gram4_run box5620_5_gram4_left_eq box5620_5_gram4_right_eq box5620_5_gram5_checked box5620_5_gram24_checked

private def box5620_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram3_right.bind (run row5620Orientation.signs 1 0x7263))).map Grid.toRows)
private def box5620_5_gram25_run0 : Option (Grid 12) := box5620_5_gram25_run0Rows.map Grid.ofRows
private theorem box5620_5_gram25_run0_eq : (box5620_5_gram3_right.bind (run row5620Orientation.signs 1 0x7263)) = box5620_5_gram25_run0 := by decide +kernel

private theorem box5620_5_gram25_run : box5620_5_gram3_right.bind (run row5620Orientation.signs 1 0x7263) = box5620_5_gram25_run0 :=
  box5620_5_gram25_run0_eq

private def box5620_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram25_run0 0 0 1 9 (62497395918159) false).map Grid.toRows)
private def box5620_5_gram25_left : Option (Grid 12) := box5620_5_gram25_leftRows.map Grid.ofRows
private theorem box5620_5_gram25_left_eq : splitChild? row5620Orientation.signs box5620_5_gram25_run0 0 0 1 9 (62497395918159) false = box5620_5_gram25_left := by decide +kernel

private def box5620_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram25_run0 0 0 1 9 (62497395918159) true).map Grid.toRows)
private def box5620_5_gram25_right : Option (Grid 12) := box5620_5_gram25_rightRows.map Grid.ofRows
private theorem box5620_5_gram25_right_eq : splitChild? row5620Orientation.signs box5620_5_gram25_run0 0 0 1 9 (62497395918159) true = box5620_5_gram25_right := by decide +kernel

private theorem box5620_5_gram26_run : box5620_5_gram25_left.bind (run row5620Orientation.signs 0 0x0) = box5620_5_gram25_left :=
  run_from_zero row5620Orientation.signs 0 box5620_5_gram25_left

private def box5620_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram25_left 0 0 3 9 (-167206537760848) false).map Grid.toRows)
private def box5620_5_gram26_left : Option (Grid 12) := box5620_5_gram26_leftRows.map Grid.ofRows
private theorem box5620_5_gram26_left_eq : splitChild? row5620Orientation.signs box5620_5_gram25_left 0 0 3 9 (-167206537760848) false = box5620_5_gram26_left := by decide +kernel

private def box5620_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram25_left 0 0 3 9 (-167206537760848) true).map Grid.toRows)
private def box5620_5_gram26_right : Option (Grid 12) := box5620_5_gram26_rightRows.map Grid.ofRows
private theorem box5620_5_gram26_right_eq : splitChild? row5620Orientation.signs box5620_5_gram25_left 0 0 3 9 (-167206537760848) true = box5620_5_gram26_right := by decide +kernel

private def box5620_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram26_left.bind (run row5620Orientation.signs 4 0xa063a697a3977693))).map Grid.toRows)
private def box5620_5_gram27_run0 : Option (Grid 12) := box5620_5_gram27_run0Rows.map Grid.ofRows
private theorem box5620_5_gram27_run0_eq : (box5620_5_gram26_left.bind (run row5620Orientation.signs 4 0xa063a697a3977693)) = box5620_5_gram27_run0 := by decide +kernel

private theorem box5620_5_gram27_run : box5620_5_gram26_left.bind (run row5620Orientation.signs 4 0xa063a697a3977693) = box5620_5_gram27_run0 :=
  box5620_5_gram27_run0_eq

private def box5620_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram27_run0 0 0 7 9 (-135871644451701) false).map Grid.toRows)
private def box5620_5_gram27_left : Option (Grid 12) := box5620_5_gram27_leftRows.map Grid.ofRows
private theorem box5620_5_gram27_left_eq : splitChild? row5620Orientation.signs box5620_5_gram27_run0 0 0 7 9 (-135871644451701) false = box5620_5_gram27_left := by decide +kernel

private def box5620_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram27_run0 0 0 7 9 (-135871644451701) true).map Grid.toRows)
private def box5620_5_gram27_right : Option (Grid 12) := box5620_5_gram27_rightRows.map Grid.ofRows
private theorem box5620_5_gram27_right_eq : splitChild? row5620Orientation.signs box5620_5_gram27_run0 0 0 7 9 (-135871644451701) true = box5620_5_gram27_right := by decide +kernel

private def box5620_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram27_left.bind (run row5620Orientation.signs 4 0x4031439191737163))).map Grid.toRows)
private def box5620_5_gram28_run0 : Option (Grid 12) := box5620_5_gram28_run0Rows.map Grid.ofRows
private theorem box5620_5_gram28_run0_eq : (box5620_5_gram27_left.bind (run row5620Orientation.signs 4 0x4031439191737163)) = box5620_5_gram28_run0 := by decide +kernel

private theorem box5620_5_gram28_run : box5620_5_gram27_left.bind (run row5620Orientation.signs 4 0x4031439191737163) = box5620_5_gram28_run0 :=
  box5620_5_gram28_run0_eq

private def box5620_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram28_run0 0 0 3 9 (-186605518170479) false).map Grid.toRows)
private def box5620_5_gram28_left : Option (Grid 12) := box5620_5_gram28_leftRows.map Grid.ofRows
private theorem box5620_5_gram28_left_eq : splitChild? row5620Orientation.signs box5620_5_gram28_run0 0 0 3 9 (-186605518170479) false = box5620_5_gram28_left := by decide +kernel

private def box5620_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram28_run0 0 0 3 9 (-186605518170479) true).map Grid.toRows)
private def box5620_5_gram28_right : Option (Grid 12) := box5620_5_gram28_rightRows.map Grid.ofRows
private theorem box5620_5_gram28_right_eq : splitChild? row5620Orientation.signs box5620_5_gram28_run0 0 0 3 9 (-186605518170479) true = box5620_5_gram28_right := by decide +kernel

private def box5620_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram28_left.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_5_gram29_run0 : Option (Grid 12) := box5620_5_gram29_run0Rows.map Grid.ofRows
private theorem box5620_5_gram29_run0_eq : (box5620_5_gram28_left.bind (run row5620Orientation.signs 1 0x9031)) = box5620_5_gram29_run0 := by decide +kernel

private theorem box5620_5_gram29_run : box5620_5_gram28_left.bind (run row5620Orientation.signs 1 0x9031) = box5620_5_gram29_run0 :=
  box5620_5_gram29_run0_eq

def box5620_5_gram29 : Tree 12 := .close 1 0x9031
private theorem box5620_5_gram29_checked : box5620_5_gram29.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram28_left = true :=
  Tree.checkToFrom_close_eq box5620_5_gram29_run (by decide +kernel)

private def box5620_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram28_right.bind (run row5620Orientation.signs 8 0x93729732321072a932a9a295729395a2a291926121903210a176a295a1939173716395a2a29192612190a697a397a1767693a19390639043))).map Grid.toRows)
private def box5620_5_gram30_run0 : Option (Grid 12) := box5620_5_gram30_run0Rows.map Grid.ofRows
private theorem box5620_5_gram30_run0_eq : (box5620_5_gram28_right.bind (run row5620Orientation.signs 8 0x93729732321072a932a9a295729395a2a291926121903210a176a295a1939173716395a2a29192612190a697a397a1767693a19390639043)) = box5620_5_gram30_run0 := by decide +kernel

private def box5620_5_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram30_run0.bind (run row5620Orientation.signs 8 0x93729732321072a932a9a295729395a2a291926121903210a176a295a1939173716395a2a2919261))).map Grid.toRows)
private def box5620_5_gram30_run8 : Option (Grid 12) := box5620_5_gram30_run8Rows.map Grid.ofRows
private theorem box5620_5_gram30_run8_eq : (box5620_5_gram30_run0.bind (run row5620Orientation.signs 8 0x93729732321072a932a9a295729395a2a291926121903210a176a295a1939173716395a2a2919261)) = box5620_5_gram30_run8 := by decide +kernel

private def box5620_5_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram30_run8.bind (run row5620Orientation.signs 8 0x93729732321072a932a9a295729395a2a291926121903210))).map Grid.toRows)
private def box5620_5_gram30_run16 : Option (Grid 12) := box5620_5_gram30_run16Rows.map Grid.ofRows
private theorem box5620_5_gram30_run16_eq : (box5620_5_gram30_run8.bind (run row5620Orientation.signs 8 0x93729732321072a932a9a295729395a2a291926121903210)) = box5620_5_gram30_run16 := by decide +kernel

private def box5620_5_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram30_run16.bind (run row5620Orientation.signs 4 0x93729732321072a9))).map Grid.toRows)
private def box5620_5_gram30_run24 : Option (Grid 12) := box5620_5_gram30_run24Rows.map Grid.ofRows
private theorem box5620_5_gram30_run24_eq : (box5620_5_gram30_run16.bind (run row5620Orientation.signs 4 0x93729732321072a9)) = box5620_5_gram30_run24 := by decide +kernel

private theorem box5620_5_gram30_run : box5620_5_gram28_right.bind (run row5620Orientation.signs 28 0x93729732321072a932a9a295729395a2a291926121903210a176a295a1939173716395a2a29192612190a697a397a1767693a19390639043) = box5620_5_gram30_run24 :=
  run_from_eq row5620Orientation.signs 8 20 0x93729732321072a932a9a295729395a2a291926121903210a176a295a1939173716395a2a29192612190a697a397a1767693a19390639043 box5620_5_gram30_run0_eq (run_from_eq row5620Orientation.signs 8 12 0x93729732321072a932a9a295729395a2a291926121903210a176a295a1939173716395a2a2919261 box5620_5_gram30_run8_eq (run_from_eq row5620Orientation.signs 8 4 0x93729732321072a932a9a295729395a2a291926121903210 box5620_5_gram30_run16_eq (box5620_5_gram30_run24_eq)))

def box5620_5_gram30 : Tree 12 := .close 28 0x93729732321072a932a9a295729395a2a291926121903210a176a295a1939173716395a2a29192612190a697a397a1767693a19390639043
private theorem box5620_5_gram30_checked : box5620_5_gram30.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram28_right = true :=
  Tree.checkToFrom_close_eq box5620_5_gram30_run (by decide +kernel)

def box5620_5_gram28 : Tree 12 := .split 4 0x4031439191737163 3 9 (-186605518170479) box5620_5_gram29 box5620_5_gram30
private theorem box5620_5_gram28_checked : box5620_5_gram28.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram27_left = true :=
  Tree.checkToFrom_split_eq box5620_5_gram28_run box5620_5_gram28_left_eq box5620_5_gram28_right_eq box5620_5_gram29_checked box5620_5_gram30_checked

private def box5620_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram27_right.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2a2914031a176a173a163716343919261a697a397769391739073))).map Grid.toRows)
private def box5620_5_gram31_run0 : Option (Grid 12) := box5620_5_gram31_run0Rows.map Grid.ofRows
private theorem box5620_5_gram31_run0_eq : (box5620_5_gram27_right.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2a2914031a176a173a163716343919261a697a397769391739073)) = box5620_5_gram31_run0 := by decide +kernel

private def box5620_5_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram31_run0.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2a2914031a176a173a163))).map Grid.toRows)
private def box5620_5_gram31_run8 : Option (Grid 12) := box5620_5_gram31_run8Rows.map Grid.ofRows
private theorem box5620_5_gram31_run8_eq : (box5620_5_gram31_run0.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2a2914031a176a173a163)) = box5620_5_gram31_run8 := by decide +kernel

private def box5620_5_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram31_run8.bind (run row5620Orientation.signs 1 0xa295))).map Grid.toRows)
private def box5620_5_gram31_run16 : Option (Grid 12) := box5620_5_gram31_run16Rows.map Grid.ofRows
private theorem box5620_5_gram31_run16_eq : (box5620_5_gram31_run8.bind (run row5620Orientation.signs 1 0xa295)) = box5620_5_gram31_run16 := by decide +kernel

private theorem box5620_5_gram31_run : box5620_5_gram27_right.bind (run row5620Orientation.signs 17 0xa29595a2a29595a2a2914031a176a173a163716343919261a697a397769391739073) = box5620_5_gram31_run16 :=
  run_from_eq row5620Orientation.signs 8 9 0xa29595a2a29595a2a2914031a176a173a163716343919261a697a397769391739073 box5620_5_gram31_run0_eq (run_from_eq row5620Orientation.signs 8 1 0xa29595a2a29595a2a2914031a176a173a163 box5620_5_gram31_run8_eq (box5620_5_gram31_run16_eq))

private def box5620_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram31_run16 0 0 3 9 (-186605518170479) false).map Grid.toRows)
private def box5620_5_gram31_left : Option (Grid 12) := box5620_5_gram31_leftRows.map Grid.ofRows
private theorem box5620_5_gram31_left_eq : splitChild? row5620Orientation.signs box5620_5_gram31_run16 0 0 3 9 (-186605518170479) false = box5620_5_gram31_left := by decide +kernel

private def box5620_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram31_run16 0 0 3 9 (-186605518170479) true).map Grid.toRows)
private def box5620_5_gram31_right : Option (Grid 12) := box5620_5_gram31_rightRows.map Grid.ofRows
private theorem box5620_5_gram31_right_eq : splitChild? row5620Orientation.signs box5620_5_gram31_run16 0 0 3 9 (-186605518170479) true = box5620_5_gram31_right := by decide +kernel

private def box5620_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram31_left.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_5_gram32_run0 : Option (Grid 12) := box5620_5_gram32_run0Rows.map Grid.ofRows
private theorem box5620_5_gram32_run0_eq : (box5620_5_gram31_left.bind (run row5620Orientation.signs 1 0x9031)) = box5620_5_gram32_run0 := by decide +kernel

private theorem box5620_5_gram32_run : box5620_5_gram31_left.bind (run row5620Orientation.signs 1 0x9031) = box5620_5_gram32_run0 :=
  box5620_5_gram32_run0_eq

def box5620_5_gram32 : Tree 12 := .close 1 0x9031
private theorem box5620_5_gram32_checked : box5620_5_gram32.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram31_left = true :=
  Tree.checkToFrom_close_eq box5620_5_gram32_run (by decide +kernel)

private def box5620_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram31_right.bind (run row5620Orientation.signs 8 0x9075904395a275a250a2a0929572a291403175907290a190219043a972a95097a176a29595a250a2a492a092a291926142902190a697a397a097a176769391739063))).map Grid.toRows)
private def box5620_5_gram33_run0 : Option (Grid 12) := box5620_5_gram33_run0Rows.map Grid.ofRows
private theorem box5620_5_gram33_run0_eq : (box5620_5_gram31_right.bind (run row5620Orientation.signs 8 0x9075904395a275a250a2a0929572a291403175907290a190219043a972a95097a176a29595a250a2a492a092a291926142902190a697a397a097a176769391739063)) = box5620_5_gram33_run0 := by decide +kernel

private def box5620_5_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram33_run0.bind (run row5620Orientation.signs 8 0x9075904395a275a250a2a0929572a291403175907290a190219043a972a95097a176a29595a250a2a492a092a29192614290))).map Grid.toRows)
private def box5620_5_gram33_run8 : Option (Grid 12) := box5620_5_gram33_run8Rows.map Grid.ofRows
private theorem box5620_5_gram33_run8_eq : (box5620_5_gram33_run0.bind (run row5620Orientation.signs 8 0x9075904395a275a250a2a0929572a291403175907290a190219043a972a95097a176a29595a250a2a492a092a29192614290)) = box5620_5_gram33_run8 := by decide +kernel

private def box5620_5_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram33_run8.bind (run row5620Orientation.signs 8 0x9075904395a275a250a2a0929572a291403175907290a190219043a972a95097a176))).map Grid.toRows)
private def box5620_5_gram33_run16 : Option (Grid 12) := box5620_5_gram33_run16Rows.map Grid.ofRows
private theorem box5620_5_gram33_run16_eq : (box5620_5_gram33_run8.bind (run row5620Orientation.signs 8 0x9075904395a275a250a2a0929572a291403175907290a190219043a972a95097a176)) = box5620_5_gram33_run16 := by decide +kernel

private def box5620_5_gram33_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram33_run16.bind (run row5620Orientation.signs 8 0x9075904395a275a250a2a0929572a2914031))).map Grid.toRows)
private def box5620_5_gram33_run24 : Option (Grid 12) := box5620_5_gram33_run24Rows.map Grid.ofRows
private theorem box5620_5_gram33_run24_eq : (box5620_5_gram33_run16.bind (run row5620Orientation.signs 8 0x9075904395a275a250a2a0929572a2914031)) = box5620_5_gram33_run24 := by decide +kernel

private def box5620_5_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram33_run24.bind (run row5620Orientation.signs 1 0x9075))).map Grid.toRows)
private def box5620_5_gram33_run32 : Option (Grid 12) := box5620_5_gram33_run32Rows.map Grid.ofRows
private theorem box5620_5_gram33_run32_eq : (box5620_5_gram33_run24.bind (run row5620Orientation.signs 1 0x9075)) = box5620_5_gram33_run32 := by decide +kernel

private theorem box5620_5_gram33_run : box5620_5_gram31_right.bind (run row5620Orientation.signs 33 0x9075904395a275a250a2a0929572a291403175907290a190219043a972a95097a176a29595a250a2a492a092a291926142902190a697a397a097a176769391739063) = box5620_5_gram33_run32 :=
  run_from_eq row5620Orientation.signs 8 25 0x9075904395a275a250a2a0929572a291403175907290a190219043a972a95097a176a29595a250a2a492a092a291926142902190a697a397a097a176769391739063 box5620_5_gram33_run0_eq (run_from_eq row5620Orientation.signs 8 17 0x9075904395a275a250a2a0929572a291403175907290a190219043a972a95097a176a29595a250a2a492a092a29192614290 box5620_5_gram33_run8_eq (run_from_eq row5620Orientation.signs 8 9 0x9075904395a275a250a2a0929572a291403175907290a190219043a972a95097a176 box5620_5_gram33_run16_eq (run_from_eq row5620Orientation.signs 8 1 0x9075904395a275a250a2a0929572a2914031 box5620_5_gram33_run24_eq (box5620_5_gram33_run32_eq))))

def box5620_5_gram33 : Tree 12 := .close 33 0x9075904395a275a250a2a0929572a291403175907290a190219043a972a95097a176a29595a250a2a492a092a291926142902190a697a397a097a176769391739063
private theorem box5620_5_gram33_checked : box5620_5_gram33.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram31_right = true :=
  Tree.checkToFrom_close_eq box5620_5_gram33_run (by decide +kernel)

def box5620_5_gram31 : Tree 12 := .split 17 0xa29595a2a29595a2a2914031a176a173a163716343919261a697a397769391739073 3 9 (-186605518170479) box5620_5_gram32 box5620_5_gram33
private theorem box5620_5_gram31_checked : box5620_5_gram31.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram27_right = true :=
  Tree.checkToFrom_split_eq box5620_5_gram31_run box5620_5_gram31_left_eq box5620_5_gram31_right_eq box5620_5_gram32_checked box5620_5_gram33_checked

def box5620_5_gram27 : Tree 12 := .split 4 0xa063a697a3977693 7 9 (-135871644451701) box5620_5_gram28 box5620_5_gram31
private theorem box5620_5_gram27_checked : box5620_5_gram27.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram26_left = true :=
  Tree.checkToFrom_split_eq box5620_5_gram27_run box5620_5_gram27_left_eq box5620_5_gram27_right_eq box5620_5_gram28_checked box5620_5_gram31_checked

private def box5620_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram26_right.bind (run row5620Orientation.signs 1 0x9063))).map Grid.toRows)
private def box5620_5_gram34_run0 : Option (Grid 12) := box5620_5_gram34_run0Rows.map Grid.ofRows
private theorem box5620_5_gram34_run0_eq : (box5620_5_gram26_right.bind (run row5620Orientation.signs 1 0x9063)) = box5620_5_gram34_run0 := by decide +kernel

private theorem box5620_5_gram34_run : box5620_5_gram26_right.bind (run row5620Orientation.signs 1 0x9063) = box5620_5_gram34_run0 :=
  box5620_5_gram34_run0_eq

private def box5620_5_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram34_run0 0 0 7 9 (-135871644451701) false).map Grid.toRows)
private def box5620_5_gram34_left : Option (Grid 12) := box5620_5_gram34_leftRows.map Grid.ofRows
private theorem box5620_5_gram34_left_eq : splitChild? row5620Orientation.signs box5620_5_gram34_run0 0 0 7 9 (-135871644451701) false = box5620_5_gram34_left := by decide +kernel

private def box5620_5_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram34_run0 0 0 7 9 (-135871644451701) true).map Grid.toRows)
private def box5620_5_gram34_right : Option (Grid 12) := box5620_5_gram34_rightRows.map Grid.ofRows
private theorem box5620_5_gram34_right_eq : splitChild? row5620Orientation.signs box5620_5_gram34_run0 0 0 7 9 (-135871644451701) true = box5620_5_gram34_right := by decide +kernel

private def box5620_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram34_left.bind (run row5620Orientation.signs 2 0xa293a397))).map Grid.toRows)
private def box5620_5_gram35_run0 : Option (Grid 12) := box5620_5_gram35_run0Rows.map Grid.ofRows
private theorem box5620_5_gram35_run0_eq : (box5620_5_gram34_left.bind (run row5620Orientation.signs 2 0xa293a397)) = box5620_5_gram35_run0 := by decide +kernel

private theorem box5620_5_gram35_run : box5620_5_gram34_left.bind (run row5620Orientation.signs 2 0xa293a397) = box5620_5_gram35_run0 :=
  box5620_5_gram35_run0_eq

private def box5620_5_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram35_run0 0 0 1 9 (40740475077922) false).map Grid.toRows)
private def box5620_5_gram35_left : Option (Grid 12) := box5620_5_gram35_leftRows.map Grid.ofRows
private theorem box5620_5_gram35_left_eq : splitChild? row5620Orientation.signs box5620_5_gram35_run0 0 0 1 9 (40740475077922) false = box5620_5_gram35_left := by decide +kernel

private def box5620_5_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram35_run0 0 0 1 9 (40740475077922) true).map Grid.toRows)
private def box5620_5_gram35_right : Option (Grid 12) := box5620_5_gram35_rightRows.map Grid.ofRows
private theorem box5620_5_gram35_right_eq : splitChild? row5620Orientation.signs box5620_5_gram35_run0 0 0 1 9 (40740475077922) true = box5620_5_gram35_right := by decide +kernel

private def box5620_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram35_left.bind (run row5620Orientation.signs 8 0x3172713272312130321072a93297a29595a2719292612130321072a9a2973297a295729395a29261213072a9a2973297a295729395a29261219072a9a295a29395a29261))).map Grid.toRows)
private def box5620_5_gram36_run0 : Option (Grid 12) := box5620_5_gram36_run0Rows.map Grid.ofRows
private theorem box5620_5_gram36_run0_eq : (box5620_5_gram35_left.bind (run row5620Orientation.signs 8 0x3172713272312130321072a93297a29595a2719292612130321072a9a2973297a295729395a29261213072a9a2973297a295729395a29261219072a9a295a29395a29261)) = box5620_5_gram36_run0 := by decide +kernel

private def box5620_5_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram36_run0.bind (run row5620Orientation.signs 8 0x3172713272312130321072a93297a29595a2719292612130321072a9a2973297a295729395a29261213072a9a2973297a2957293))).map Grid.toRows)
private def box5620_5_gram36_run8 : Option (Grid 12) := box5620_5_gram36_run8Rows.map Grid.ofRows
private theorem box5620_5_gram36_run8_eq : (box5620_5_gram36_run0.bind (run row5620Orientation.signs 8 0x3172713272312130321072a93297a29595a2719292612130321072a9a2973297a295729395a29261213072a9a2973297a2957293)) = box5620_5_gram36_run8 := by decide +kernel

private def box5620_5_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram36_run8.bind (run row5620Orientation.signs 8 0x3172713272312130321072a93297a29595a2719292612130321072a9a2973297a2957293))).map Grid.toRows)
private def box5620_5_gram36_run16 : Option (Grid 12) := box5620_5_gram36_run16Rows.map Grid.ofRows
private theorem box5620_5_gram36_run16_eq : (box5620_5_gram36_run8.bind (run row5620Orientation.signs 8 0x3172713272312130321072a93297a29595a2719292612130321072a9a2973297a2957293)) = box5620_5_gram36_run16 := by decide +kernel

private def box5620_5_gram36_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram36_run16.bind (run row5620Orientation.signs 8 0x3172713272312130321072a93297a29595a27192))).map Grid.toRows)
private def box5620_5_gram36_run24 : Option (Grid 12) := box5620_5_gram36_run24Rows.map Grid.ofRows
private theorem box5620_5_gram36_run24_eq : (box5620_5_gram36_run16.bind (run row5620Orientation.signs 8 0x3172713272312130321072a93297a29595a27192)) = box5620_5_gram36_run24 := by decide +kernel

private def box5620_5_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram36_run24.bind (run row5620Orientation.signs 2 0x31727132))).map Grid.toRows)
private def box5620_5_gram36_run32 : Option (Grid 12) := box5620_5_gram36_run32Rows.map Grid.ofRows
private theorem box5620_5_gram36_run32_eq : (box5620_5_gram36_run24.bind (run row5620Orientation.signs 2 0x31727132)) = box5620_5_gram36_run32 := by decide +kernel

private theorem box5620_5_gram36_run : box5620_5_gram35_left.bind (run row5620Orientation.signs 34 0x3172713272312130321072a93297a29595a2719292612130321072a9a2973297a295729395a29261213072a9a2973297a295729395a29261219072a9a295a29395a29261) = box5620_5_gram36_run32 :=
  run_from_eq row5620Orientation.signs 8 26 0x3172713272312130321072a93297a29595a2719292612130321072a9a2973297a295729395a29261213072a9a2973297a295729395a29261219072a9a295a29395a29261 box5620_5_gram36_run0_eq (run_from_eq row5620Orientation.signs 8 18 0x3172713272312130321072a93297a29595a2719292612130321072a9a2973297a295729395a29261213072a9a2973297a2957293 box5620_5_gram36_run8_eq (run_from_eq row5620Orientation.signs 8 10 0x3172713272312130321072a93297a29595a2719292612130321072a9a2973297a2957293 box5620_5_gram36_run16_eq (run_from_eq row5620Orientation.signs 8 2 0x3172713272312130321072a93297a29595a27192 box5620_5_gram36_run24_eq (box5620_5_gram36_run32_eq))))

def box5620_5_gram36 : Tree 12 := .close 34 0x3172713272312130321072a93297a29595a2719292612130321072a9a2973297a295729395a29261213072a9a2973297a295729395a29261219072a9a295a29395a29261
private theorem box5620_5_gram36_checked : box5620_5_gram36.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram35_left = true :=
  Tree.checkToFrom_close_eq box5620_5_gram36_run (by decide +kernel)

private def box5620_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram35_right.bind (run row5620Orientation.signs 6 0x816282918194983282918194))).map Grid.toRows)
private def box5620_5_gram37_run0 : Option (Grid 12) := box5620_5_gram37_run0Rows.map Grid.ofRows
private theorem box5620_5_gram37_run0_eq : (box5620_5_gram35_right.bind (run row5620Orientation.signs 6 0x816282918194983282918194)) = box5620_5_gram37_run0 := by decide +kernel

private theorem box5620_5_gram37_run : box5620_5_gram35_right.bind (run row5620Orientation.signs 6 0x816282918194983282918194) = box5620_5_gram37_run0 :=
  box5620_5_gram37_run0_eq

private def box5620_5_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram37_run0 0 0 3 9 (-147807557351217) false).map Grid.toRows)
private def box5620_5_gram37_left : Option (Grid 12) := box5620_5_gram37_leftRows.map Grid.ofRows
private theorem box5620_5_gram37_left_eq : splitChild? row5620Orientation.signs box5620_5_gram37_run0 0 0 3 9 (-147807557351217) false = box5620_5_gram37_left := by decide +kernel

private def box5620_5_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram37_run0 0 0 3 9 (-147807557351217) true).map Grid.toRows)
private def box5620_5_gram37_right : Option (Grid 12) := box5620_5_gram37_rightRows.map Grid.ofRows
private theorem box5620_5_gram37_right_eq : splitChild? row5620Orientation.signs box5620_5_gram37_run0 0 0 3 9 (-147807557351217) true = box5620_5_gram37_right := by decide +kernel

private def box5620_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram37_left.bind (run row5620Orientation.signs 8 0x834282914291984192419821432142308130213032a983969286a29581944283408395a28062a29182919261984181303210a176a2957163804395a280628291429180312190a697a397839681947693a293a19390639843439140919031))).map Grid.toRows)
private def box5620_5_gram38_run0 : Option (Grid 12) := box5620_5_gram38_run0Rows.map Grid.ofRows
private theorem box5620_5_gram38_run0_eq : (box5620_5_gram37_left.bind (run row5620Orientation.signs 8 0x834282914291984192419821432142308130213032a983969286a29581944283408395a28062a29182919261984181303210a176a2957163804395a280628291429180312190a697a397839681947693a293a19390639843439140919031)) = box5620_5_gram38_run0 := by decide +kernel

private def box5620_5_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram38_run0.bind (run row5620Orientation.signs 8 0x834282914291984192419821432142308130213032a983969286a29581944283408395a28062a29182919261984181303210a176a2957163804395a280628291429180312190a697a39783968194))).map Grid.toRows)
private def box5620_5_gram38_run8 : Option (Grid 12) := box5620_5_gram38_run8Rows.map Grid.ofRows
private theorem box5620_5_gram38_run8_eq : (box5620_5_gram38_run0.bind (run row5620Orientation.signs 8 0x834282914291984192419821432142308130213032a983969286a29581944283408395a28062a29182919261984181303210a176a2957163804395a280628291429180312190a697a39783968194)) = box5620_5_gram38_run8 := by decide +kernel

private def box5620_5_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram38_run8.bind (run row5620Orientation.signs 8 0x834282914291984192419821432142308130213032a983969286a29581944283408395a28062a29182919261984181303210a176a2957163804395a28062))).map Grid.toRows)
private def box5620_5_gram38_run16 : Option (Grid 12) := box5620_5_gram38_run16Rows.map Grid.ofRows
private theorem box5620_5_gram38_run16_eq : (box5620_5_gram38_run8.bind (run row5620Orientation.signs 8 0x834282914291984192419821432142308130213032a983969286a29581944283408395a28062a29182919261984181303210a176a2957163804395a28062)) = box5620_5_gram38_run16 := by decide +kernel

private def box5620_5_gram38_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram38_run16.bind (run row5620Orientation.signs 8 0x834282914291984192419821432142308130213032a983969286a29581944283408395a28062a291829192619841))).map Grid.toRows)
private def box5620_5_gram38_run24 : Option (Grid 12) := box5620_5_gram38_run24Rows.map Grid.ofRows
private theorem box5620_5_gram38_run24_eq : (box5620_5_gram38_run16.bind (run row5620Orientation.signs 8 0x834282914291984192419821432142308130213032a983969286a29581944283408395a28062a291829192619841)) = box5620_5_gram38_run24 := by decide +kernel

private def box5620_5_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram38_run24.bind (run row5620Orientation.signs 8 0x834282914291984192419821432142308130213032a983969286a2958194))).map Grid.toRows)
private def box5620_5_gram38_run32 : Option (Grid 12) := box5620_5_gram38_run32Rows.map Grid.ofRows
private theorem box5620_5_gram38_run32_eq : (box5620_5_gram38_run24.bind (run row5620Orientation.signs 8 0x834282914291984192419821432142308130213032a983969286a2958194)) = box5620_5_gram38_run32 := by decide +kernel

private def box5620_5_gram38_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram38_run32.bind (run row5620Orientation.signs 7 0x8342829142919841924198214321))).map Grid.toRows)
private def box5620_5_gram38_run40 : Option (Grid 12) := box5620_5_gram38_run40Rows.map Grid.ofRows
private theorem box5620_5_gram38_run40_eq : (box5620_5_gram38_run32.bind (run row5620Orientation.signs 7 0x8342829142919841924198214321)) = box5620_5_gram38_run40 := by decide +kernel

private theorem box5620_5_gram38_run : box5620_5_gram37_left.bind (run row5620Orientation.signs 47 0x834282914291984192419821432142308130213032a983969286a29581944283408395a28062a29182919261984181303210a176a2957163804395a280628291429180312190a697a397839681947693a293a19390639843439140919031) = box5620_5_gram38_run40 :=
  run_from_eq row5620Orientation.signs 8 39 0x834282914291984192419821432142308130213032a983969286a29581944283408395a28062a29182919261984181303210a176a2957163804395a280628291429180312190a697a397839681947693a293a19390639843439140919031 box5620_5_gram38_run0_eq (run_from_eq row5620Orientation.signs 8 31 0x834282914291984192419821432142308130213032a983969286a29581944283408395a28062a29182919261984181303210a176a2957163804395a280628291429180312190a697a39783968194 box5620_5_gram38_run8_eq (run_from_eq row5620Orientation.signs 8 23 0x834282914291984192419821432142308130213032a983969286a29581944283408395a28062a29182919261984181303210a176a2957163804395a28062 box5620_5_gram38_run16_eq (run_from_eq row5620Orientation.signs 8 15 0x834282914291984192419821432142308130213032a983969286a29581944283408395a28062a291829192619841 box5620_5_gram38_run24_eq (run_from_eq row5620Orientation.signs 8 7 0x834282914291984192419821432142308130213032a983969286a2958194 box5620_5_gram38_run32_eq (box5620_5_gram38_run40_eq)))))

def box5620_5_gram38 : Tree 12 := .close 47 0x834282914291984192419821432142308130213032a983969286a29581944283408395a28062a29182919261984181303210a176a2957163804395a280628291429180312190a697a397839681947693a293a19390639843439140919031
private theorem box5620_5_gram38_checked : box5620_5_gram38.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram37_left = true :=
  Tree.checkToFrom_close_eq box5620_5_gram38_run (by decide +kernel)

private def box5620_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram37_right.bind (run row5620Orientation.signs 8 0x21a99286a176a2959184a18395a271928162a832a2918291984198219521813021305120321072a951a9839632969286a2958194a893729395a2806250629832a1326032829198418031813021303210a89683963296a1768194a693a2937163806298328291926180312130a3978396329681947693a1939832))).map Grid.toRows)
private def box5620_5_gram39_run0 : Option (Grid 12) := box5620_5_gram39_run0Rows.map Grid.ofRows
private theorem box5620_5_gram39_run0_eq : (box5620_5_gram37_right.bind (run row5620Orientation.signs 8 0x21a99286a176a2959184a18395a271928162a832a2918291984198219521813021305120321072a951a9839632969286a2958194a893729395a2806250629832a1326032829198418031813021303210a89683963296a1768194a693a2937163806298328291926180312130a3978396329681947693a1939832)) = box5620_5_gram39_run0 := by decide +kernel

private def box5620_5_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram39_run0.bind (run row5620Orientation.signs 8 0x21a99286a176a2959184a18395a271928162a832a2918291984198219521813021305120321072a951a9839632969286a2958194a893729395a2806250629832a1326032829198418031813021303210a89683963296a1768194a693a293716380629832829192618031))).map Grid.toRows)
private def box5620_5_gram39_run8 : Option (Grid 12) := box5620_5_gram39_run8Rows.map Grid.ofRows
private theorem box5620_5_gram39_run8_eq : (box5620_5_gram39_run0.bind (run row5620Orientation.signs 8 0x21a99286a176a2959184a18395a271928162a832a2918291984198219521813021305120321072a951a9839632969286a2958194a893729395a2806250629832a1326032829198418031813021303210a89683963296a1768194a693a293716380629832829192618031)) = box5620_5_gram39_run8 := by decide +kernel

private def box5620_5_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram39_run8.bind (run row5620Orientation.signs 8 0x21a99286a176a2959184a18395a271928162a832a2918291984198219521813021305120321072a951a9839632969286a2958194a893729395a2806250629832a1326032829198418031813021303210a89683963296a1768194))).map Grid.toRows)
private def box5620_5_gram39_run16 : Option (Grid 12) := box5620_5_gram39_run16Rows.map Grid.ofRows
private theorem box5620_5_gram39_run16_eq : (box5620_5_gram39_run8.bind (run row5620Orientation.signs 8 0x21a99286a176a2959184a18395a271928162a832a2918291984198219521813021305120321072a951a9839632969286a2958194a893729395a2806250629832a1326032829198418031813021303210a89683963296a1768194)) = box5620_5_gram39_run16 := by decide +kernel

private def box5620_5_gram39_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram39_run16.bind (run row5620Orientation.signs 8 0x21a99286a176a2959184a18395a271928162a832a2918291984198219521813021305120321072a951a9839632969286a2958194a893729395a2806250629832a1326032829198418031))).map Grid.toRows)
private def box5620_5_gram39_run24 : Option (Grid 12) := box5620_5_gram39_run24Rows.map Grid.ofRows
private theorem box5620_5_gram39_run24_eq : (box5620_5_gram39_run16.bind (run row5620Orientation.signs 8 0x21a99286a176a2959184a18395a271928162a832a2918291984198219521813021305120321072a951a9839632969286a2958194a893729395a2806250629832a1326032829198418031)) = box5620_5_gram39_run24 := by decide +kernel

private def box5620_5_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram39_run24.bind (run row5620Orientation.signs 8 0x21a99286a176a2959184a18395a271928162a832a2918291984198219521813021305120321072a951a9839632969286a2958194a893729395a2))).map Grid.toRows)
private def box5620_5_gram39_run32 : Option (Grid 12) := box5620_5_gram39_run32Rows.map Grid.ofRows
private theorem box5620_5_gram39_run32_eq : (box5620_5_gram39_run24.bind (run row5620Orientation.signs 8 0x21a99286a176a2959184a18395a271928162a832a2918291984198219521813021305120321072a951a9839632969286a2958194a893729395a2)) = box5620_5_gram39_run32 := by decide +kernel

private def box5620_5_gram39_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram39_run32.bind (run row5620Orientation.signs 8 0x21a99286a176a2959184a18395a271928162a832a2918291984198219521813021305120321072a951a9))).map Grid.toRows)
private def box5620_5_gram39_run40 : Option (Grid 12) := box5620_5_gram39_run40Rows.map Grid.ofRows
private theorem box5620_5_gram39_run40_eq : (box5620_5_gram39_run32.bind (run row5620Orientation.signs 8 0x21a99286a176a2959184a18395a271928162a832a2918291984198219521813021305120321072a951a9)) = box5620_5_gram39_run40 := by decide +kernel

private def box5620_5_gram39_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram39_run40.bind (run row5620Orientation.signs 8 0x21a99286a176a2959184a18395a271928162a832a29182919841))).map Grid.toRows)
private def box5620_5_gram39_run48 : Option (Grid 12) := box5620_5_gram39_run48Rows.map Grid.ofRows
private theorem box5620_5_gram39_run48_eq : (box5620_5_gram39_run40.bind (run row5620Orientation.signs 8 0x21a99286a176a2959184a18395a271928162a832a29182919841)) = box5620_5_gram39_run48 := by decide +kernel

private def box5620_5_gram39_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram39_run48.bind (run row5620Orientation.signs 5 0x21a99286a176a2959184))).map Grid.toRows)
private def box5620_5_gram39_run56 : Option (Grid 12) := box5620_5_gram39_run56Rows.map Grid.ofRows
private theorem box5620_5_gram39_run56_eq : (box5620_5_gram39_run48.bind (run row5620Orientation.signs 5 0x21a99286a176a2959184)) = box5620_5_gram39_run56 := by decide +kernel

private theorem box5620_5_gram39_run : box5620_5_gram37_right.bind (run row5620Orientation.signs 61 0x21a99286a176a2959184a18395a271928162a832a2918291984198219521813021305120321072a951a9839632969286a2958194a893729395a2806250629832a1326032829198418031813021303210a89683963296a1768194a693a2937163806298328291926180312130a3978396329681947693a1939832) = box5620_5_gram39_run56 :=
  run_from_eq row5620Orientation.signs 8 53 0x21a99286a176a2959184a18395a271928162a832a2918291984198219521813021305120321072a951a9839632969286a2958194a893729395a2806250629832a1326032829198418031813021303210a89683963296a1768194a693a2937163806298328291926180312130a3978396329681947693a1939832 box5620_5_gram39_run0_eq (run_from_eq row5620Orientation.signs 8 45 0x21a99286a176a2959184a18395a271928162a832a2918291984198219521813021305120321072a951a9839632969286a2958194a893729395a2806250629832a1326032829198418031813021303210a89683963296a1768194a693a293716380629832829192618031 box5620_5_gram39_run8_eq (run_from_eq row5620Orientation.signs 8 37 0x21a99286a176a2959184a18395a271928162a832a2918291984198219521813021305120321072a951a9839632969286a2958194a893729395a2806250629832a1326032829198418031813021303210a89683963296a1768194 box5620_5_gram39_run16_eq (run_from_eq row5620Orientation.signs 8 29 0x21a99286a176a2959184a18395a271928162a832a2918291984198219521813021305120321072a951a9839632969286a2958194a893729395a2806250629832a1326032829198418031 box5620_5_gram39_run24_eq (run_from_eq row5620Orientation.signs 8 21 0x21a99286a176a2959184a18395a271928162a832a2918291984198219521813021305120321072a951a9839632969286a2958194a893729395a2 box5620_5_gram39_run32_eq (run_from_eq row5620Orientation.signs 8 13 0x21a99286a176a2959184a18395a271928162a832a2918291984198219521813021305120321072a951a9 box5620_5_gram39_run40_eq (run_from_eq row5620Orientation.signs 8 5 0x21a99286a176a2959184a18395a271928162a832a29182919841 box5620_5_gram39_run48_eq (box5620_5_gram39_run56_eq)))))))

def box5620_5_gram39 : Tree 12 := .close 61 0x21a99286a176a2959184a18395a271928162a832a2918291984198219521813021305120321072a951a9839632969286a2958194a893729395a2806250629832a1326032829198418031813021303210a89683963296a1768194a693a2937163806298328291926180312130a3978396329681947693a1939832
private theorem box5620_5_gram39_checked : box5620_5_gram39.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram37_right = true :=
  Tree.checkToFrom_close_eq box5620_5_gram39_run (by decide +kernel)

def box5620_5_gram37 : Tree 12 := .split 6 0x816282918194983282918194 3 9 (-147807557351217) box5620_5_gram38 box5620_5_gram39
private theorem box5620_5_gram37_checked : box5620_5_gram37.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram35_right = true :=
  Tree.checkToFrom_split_eq box5620_5_gram37_run box5620_5_gram37_left_eq box5620_5_gram37_right_eq box5620_5_gram38_checked box5620_5_gram39_checked

def box5620_5_gram35 : Tree 12 := .split 2 0xa293a397 1 9 (40740475077922) box5620_5_gram36 box5620_5_gram37
private theorem box5620_5_gram35_checked : box5620_5_gram35.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram34_left = true :=
  Tree.checkToFrom_split_eq box5620_5_gram35_run box5620_5_gram35_left_eq box5620_5_gram35_right_eq box5620_5_gram36_checked box5620_5_gram37_checked

private def box5620_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram34_right.bind (run row5620Orientation.signs 8 0xa29595a27431a176a295a293a1737163a06395a2a697a397a29776937293))).map Grid.toRows)
private def box5620_5_gram40_run0 : Option (Grid 12) := box5620_5_gram40_run0Rows.map Grid.ofRows
private theorem box5620_5_gram40_run0_eq : (box5620_5_gram34_right.bind (run row5620Orientation.signs 8 0xa29595a27431a176a295a293a1737163a06395a2a697a397a29776937293)) = box5620_5_gram40_run0 := by decide +kernel

private def box5620_5_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram40_run0.bind (run row5620Orientation.signs 7 0xa29595a27431a176a295a293a173))).map Grid.toRows)
private def box5620_5_gram40_run8 : Option (Grid 12) := box5620_5_gram40_run8Rows.map Grid.ofRows
private theorem box5620_5_gram40_run8_eq : (box5620_5_gram40_run0.bind (run row5620Orientation.signs 7 0xa29595a27431a176a295a293a173)) = box5620_5_gram40_run8 := by decide +kernel

private theorem box5620_5_gram40_run : box5620_5_gram34_right.bind (run row5620Orientation.signs 15 0xa29595a27431a176a295a293a1737163a06395a2a697a397a29776937293) = box5620_5_gram40_run8 :=
  run_from_eq row5620Orientation.signs 8 7 0xa29595a27431a176a295a293a1737163a06395a2a697a397a29776937293 box5620_5_gram40_run0_eq (box5620_5_gram40_run8_eq)

private def box5620_5_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram40_run8 0 0 1 9 (40740475077922) false).map Grid.toRows)
private def box5620_5_gram40_left : Option (Grid 12) := box5620_5_gram40_leftRows.map Grid.ofRows
private theorem box5620_5_gram40_left_eq : splitChild? row5620Orientation.signs box5620_5_gram40_run8 0 0 1 9 (40740475077922) false = box5620_5_gram40_left := by decide +kernel

private def box5620_5_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram40_run8 0 0 1 9 (40740475077922) true).map Grid.toRows)
private def box5620_5_gram40_right : Option (Grid 12) := box5620_5_gram40_rightRows.map Grid.ofRows
private theorem box5620_5_gram40_right_eq : splitChild? row5620Orientation.signs box5620_5_gram40_run8 0 0 1 9 (40740475077922) true = box5620_5_gram40_right := by decide +kernel

private def box5620_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram40_left.bind (run row5620Orientation.signs 8 0x72a5a2957593729395a2a291926121305320321053a73297509772a5a2957293a173906395a250a27192a092a1326032a29192617590213032103297a17672a5a2957293906395a27192907250626032a691a2919261326175902190321072a9a176a295906395a2719250626032a691a291926132612190321072a9a295a173906395a271926032a29192612190321072a9a176a295906395a271926032a29192613261219072a9a176a295a17395a2a29192617190))).map Grid.toRows)
private def box5620_5_gram41_run0 : Option (Grid 12) := box5620_5_gram41_run0Rows.map Grid.ofRows
private theorem box5620_5_gram41_run0_eq : (box5620_5_gram40_left.bind (run row5620Orientation.signs 8 0x72a5a2957593729395a2a291926121305320321053a73297509772a5a2957293a173906395a250a27192a092a1326032a29192617590213032103297a17672a5a2957293906395a27192907250626032a691a2919261326175902190321072a9a176a295906395a2719250626032a691a291926132612190321072a9a295a173906395a271926032a29192612190321072a9a176a295906395a271926032a29192613261219072a9a176a295a17395a2a29192617190)) = box5620_5_gram41_run0 := by decide +kernel

private def box5620_5_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram41_run0.bind (run row5620Orientation.signs 8 0x72a5a2957593729395a2a291926121305320321053a73297509772a5a2957293a173906395a250a27192a092a1326032a29192617590213032103297a17672a5a2957293906395a27192907250626032a691a2919261326175902190321072a9a176a295906395a2719250626032a691a291926132612190321072a9a295a173906395a271926032a29192612190321072a9a176a295906395a271926032a291926132612190))).map Grid.toRows)
private def box5620_5_gram41_run8 : Option (Grid 12) := box5620_5_gram41_run8Rows.map Grid.ofRows
private theorem box5620_5_gram41_run8_eq : (box5620_5_gram41_run0.bind (run row5620Orientation.signs 8 0x72a5a2957593729395a2a291926121305320321053a73297509772a5a2957293a173906395a250a27192a092a1326032a29192617590213032103297a17672a5a2957293906395a27192907250626032a691a2919261326175902190321072a9a176a295906395a2719250626032a691a291926132612190321072a9a295a173906395a271926032a29192612190321072a9a176a295906395a271926032a291926132612190)) = box5620_5_gram41_run8 := by decide +kernel

private def box5620_5_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram41_run8.bind (run row5620Orientation.signs 8 0x72a5a2957593729395a2a291926121305320321053a73297509772a5a2957293a173906395a250a27192a092a1326032a29192617590213032103297a17672a5a2957293906395a27192907250626032a691a2919261326175902190321072a9a176a295906395a2719250626032a691a291926132612190321072a9a295a173906395a271926032a29192612190321072a9a176a295))).map Grid.toRows)
private def box5620_5_gram41_run16 : Option (Grid 12) := box5620_5_gram41_run16Rows.map Grid.ofRows
private theorem box5620_5_gram41_run16_eq : (box5620_5_gram41_run8.bind (run row5620Orientation.signs 8 0x72a5a2957593729395a2a291926121305320321053a73297509772a5a2957293a173906395a250a27192a092a1326032a29192617590213032103297a17672a5a2957293906395a27192907250626032a691a2919261326175902190321072a9a176a295906395a2719250626032a691a291926132612190321072a9a295a173906395a271926032a29192612190321072a9a176a295)) = box5620_5_gram41_run16 := by decide +kernel

private def box5620_5_gram41_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram41_run16.bind (run row5620Orientation.signs 8 0x72a5a2957593729395a2a291926121305320321053a73297509772a5a2957293a173906395a250a27192a092a1326032a29192617590213032103297a17672a5a2957293906395a27192907250626032a691a2919261326175902190321072a9a176a295906395a2719250626032a691a291926132612190321072a9a295a173906395a27192))).map Grid.toRows)
private def box5620_5_gram41_run24 : Option (Grid 12) := box5620_5_gram41_run24Rows.map Grid.ofRows
private theorem box5620_5_gram41_run24_eq : (box5620_5_gram41_run16.bind (run row5620Orientation.signs 8 0x72a5a2957593729395a2a291926121305320321053a73297509772a5a2957293a173906395a250a27192a092a1326032a29192617590213032103297a17672a5a2957293906395a27192907250626032a691a2919261326175902190321072a9a176a295906395a2719250626032a691a291926132612190321072a9a295a173906395a27192)) = box5620_5_gram41_run24 := by decide +kernel

private def box5620_5_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram41_run24.bind (run row5620Orientation.signs 8 0x72a5a2957593729395a2a291926121305320321053a73297509772a5a2957293a173906395a250a27192a092a1326032a29192617590213032103297a17672a5a2957293906395a27192907250626032a691a2919261326175902190321072a9a176a295906395a2719250626032a691a29192613261))).map Grid.toRows)
private def box5620_5_gram41_run32 : Option (Grid 12) := box5620_5_gram41_run32Rows.map Grid.ofRows
private theorem box5620_5_gram41_run32_eq : (box5620_5_gram41_run24.bind (run row5620Orientation.signs 8 0x72a5a2957593729395a2a291926121305320321053a73297509772a5a2957293a173906395a250a27192a092a1326032a29192617590213032103297a17672a5a2957293906395a27192907250626032a691a2919261326175902190321072a9a176a295906395a2719250626032a691a29192613261)) = box5620_5_gram41_run32 := by decide +kernel

private def box5620_5_gram41_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram41_run32.bind (run row5620Orientation.signs 8 0x72a5a2957593729395a2a291926121305320321053a73297509772a5a2957293a173906395a250a27192a092a1326032a29192617590213032103297a17672a5a2957293906395a27192907250626032a691a2919261326175902190321072a9a176a2959063))).map Grid.toRows)
private def box5620_5_gram41_run40 : Option (Grid 12) := box5620_5_gram41_run40Rows.map Grid.ofRows
private theorem box5620_5_gram41_run40_eq : (box5620_5_gram41_run32.bind (run row5620Orientation.signs 8 0x72a5a2957593729395a2a291926121305320321053a73297509772a5a2957293a173906395a250a27192a092a1326032a29192617590213032103297a17672a5a2957293906395a27192907250626032a691a2919261326175902190321072a9a176a2959063)) = box5620_5_gram41_run40 := by decide +kernel

private def box5620_5_gram41_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram41_run40.bind (run row5620Orientation.signs 8 0x72a5a2957593729395a2a291926121305320321053a73297509772a5a2957293a173906395a250a27192a092a1326032a29192617590213032103297a17672a5a2957293906395a27192907250626032a691a2919261))).map Grid.toRows)
private def box5620_5_gram41_run48 : Option (Grid 12) := box5620_5_gram41_run48Rows.map Grid.ofRows
private theorem box5620_5_gram41_run48_eq : (box5620_5_gram41_run40.bind (run row5620Orientation.signs 8 0x72a5a2957593729395a2a291926121305320321053a73297509772a5a2957293a173906395a250a27192a092a1326032a29192617590213032103297a17672a5a2957293906395a27192907250626032a691a2919261)) = box5620_5_gram41_run48 := by decide +kernel

private def box5620_5_gram41_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram41_run48.bind (run row5620Orientation.signs 8 0x72a5a2957593729395a2a291926121305320321053a73297509772a5a2957293a173906395a250a27192a092a1326032a29192617590213032103297a17672a5a29572939063))).map Grid.toRows)
private def box5620_5_gram41_run56 : Option (Grid 12) := box5620_5_gram41_run56Rows.map Grid.ofRows
private theorem box5620_5_gram41_run56_eq : (box5620_5_gram41_run48.bind (run row5620Orientation.signs 8 0x72a5a2957593729395a2a291926121305320321053a73297509772a5a2957293a173906395a250a27192a092a1326032a29192617590213032103297a17672a5a29572939063)) = box5620_5_gram41_run56 := by decide +kernel

private def box5620_5_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram41_run56.bind (run row5620Orientation.signs 8 0x72a5a2957593729395a2a291926121305320321053a73297509772a5a2957293a173906395a250a27192a092a1326032a29192617590))).map Grid.toRows)
private def box5620_5_gram41_run64 : Option (Grid 12) := box5620_5_gram41_run64Rows.map Grid.ofRows
private theorem box5620_5_gram41_run64_eq : (box5620_5_gram41_run56.bind (run row5620Orientation.signs 8 0x72a5a2957593729395a2a291926121305320321053a73297509772a5a2957293a173906395a250a27192a092a1326032a29192617590)) = box5620_5_gram41_run64 := by decide +kernel

private def box5620_5_gram41_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram41_run64.bind (run row5620Orientation.signs 8 0x72a5a2957593729395a2a291926121305320321053a73297509772a5a2957293a173906395a2))).map Grid.toRows)
private def box5620_5_gram41_run72 : Option (Grid 12) := box5620_5_gram41_run72Rows.map Grid.ofRows
private theorem box5620_5_gram41_run72_eq : (box5620_5_gram41_run64.bind (run row5620Orientation.signs 8 0x72a5a2957593729395a2a291926121305320321053a73297509772a5a2957293a173906395a2)) = box5620_5_gram41_run72 := by decide +kernel

private def box5620_5_gram41_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram41_run72.bind (run row5620Orientation.signs 8 0x72a5a2957593729395a2a291926121305320321053a7))).map Grid.toRows)
private def box5620_5_gram41_run80 : Option (Grid 12) := box5620_5_gram41_run80Rows.map Grid.ofRows
private theorem box5620_5_gram41_run80_eq : (box5620_5_gram41_run72.bind (run row5620Orientation.signs 8 0x72a5a2957593729395a2a291926121305320321053a7)) = box5620_5_gram41_run80 := by decide +kernel

private def box5620_5_gram41_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram41_run80.bind (run row5620Orientation.signs 3 0x72a5a2957593))).map Grid.toRows)
private def box5620_5_gram41_run88 : Option (Grid 12) := box5620_5_gram41_run88Rows.map Grid.ofRows
private theorem box5620_5_gram41_run88_eq : (box5620_5_gram41_run80.bind (run row5620Orientation.signs 3 0x72a5a2957593)) = box5620_5_gram41_run88 := by decide +kernel

private theorem box5620_5_gram41_run : box5620_5_gram40_left.bind (run row5620Orientation.signs 91 0x72a5a2957593729395a2a291926121305320321053a73297509772a5a2957293a173906395a250a27192a092a1326032a29192617590213032103297a17672a5a2957293906395a27192907250626032a691a2919261326175902190321072a9a176a295906395a2719250626032a691a291926132612190321072a9a295a173906395a271926032a29192612190321072a9a176a295906395a271926032a29192613261219072a9a176a295a17395a2a29192617190) = box5620_5_gram41_run88 :=
  run_from_eq row5620Orientation.signs 8 83 0x72a5a2957593729395a2a291926121305320321053a73297509772a5a2957293a173906395a250a27192a092a1326032a29192617590213032103297a17672a5a2957293906395a27192907250626032a691a2919261326175902190321072a9a176a295906395a2719250626032a691a291926132612190321072a9a295a173906395a271926032a29192612190321072a9a176a295906395a271926032a29192613261219072a9a176a295a17395a2a29192617190 box5620_5_gram41_run0_eq (run_from_eq row5620Orientation.signs 8 75 0x72a5a2957593729395a2a291926121305320321053a73297509772a5a2957293a173906395a250a27192a092a1326032a29192617590213032103297a17672a5a2957293906395a27192907250626032a691a2919261326175902190321072a9a176a295906395a2719250626032a691a291926132612190321072a9a295a173906395a271926032a29192612190321072a9a176a295906395a271926032a291926132612190 box5620_5_gram41_run8_eq (run_from_eq row5620Orientation.signs 8 67 0x72a5a2957593729395a2a291926121305320321053a73297509772a5a2957293a173906395a250a27192a092a1326032a29192617590213032103297a17672a5a2957293906395a27192907250626032a691a2919261326175902190321072a9a176a295906395a2719250626032a691a291926132612190321072a9a295a173906395a271926032a29192612190321072a9a176a295 box5620_5_gram41_run16_eq (run_from_eq row5620Orientation.signs 8 59 0x72a5a2957593729395a2a291926121305320321053a73297509772a5a2957293a173906395a250a27192a092a1326032a29192617590213032103297a17672a5a2957293906395a27192907250626032a691a2919261326175902190321072a9a176a295906395a2719250626032a691a291926132612190321072a9a295a173906395a27192 box5620_5_gram41_run24_eq (run_from_eq row5620Orientation.signs 8 51 0x72a5a2957593729395a2a291926121305320321053a73297509772a5a2957293a173906395a250a27192a092a1326032a29192617590213032103297a17672a5a2957293906395a27192907250626032a691a2919261326175902190321072a9a176a295906395a2719250626032a691a29192613261 box5620_5_gram41_run32_eq (run_from_eq row5620Orientation.signs 8 43 0x72a5a2957593729395a2a291926121305320321053a73297509772a5a2957293a173906395a250a27192a092a1326032a29192617590213032103297a17672a5a2957293906395a27192907250626032a691a2919261326175902190321072a9a176a2959063 box5620_5_gram41_run40_eq (run_from_eq row5620Orientation.signs 8 35 0x72a5a2957593729395a2a291926121305320321053a73297509772a5a2957293a173906395a250a27192a092a1326032a29192617590213032103297a17672a5a2957293906395a27192907250626032a691a2919261 box5620_5_gram41_run48_eq (run_from_eq row5620Orientation.signs 8 27 0x72a5a2957593729395a2a291926121305320321053a73297509772a5a2957293a173906395a250a27192a092a1326032a29192617590213032103297a17672a5a29572939063 box5620_5_gram41_run56_eq (run_from_eq row5620Orientation.signs 8 19 0x72a5a2957593729395a2a291926121305320321053a73297509772a5a2957293a173906395a250a27192a092a1326032a29192617590 box5620_5_gram41_run64_eq (run_from_eq row5620Orientation.signs 8 11 0x72a5a2957593729395a2a291926121305320321053a73297509772a5a2957293a173906395a2 box5620_5_gram41_run72_eq (run_from_eq row5620Orientation.signs 8 3 0x72a5a2957593729395a2a291926121305320321053a7 box5620_5_gram41_run80_eq (box5620_5_gram41_run88_eq)))))))))))

def box5620_5_gram41 : Tree 12 := .close 91 0x72a5a2957593729395a2a291926121305320321053a73297509772a5a2957293a173906395a250a27192a092a1326032a29192617590213032103297a17672a5a2957293906395a27192907250626032a691a2919261326175902190321072a9a176a295906395a2719250626032a691a291926132612190321072a9a295a173906395a271926032a29192612190321072a9a176a295906395a271926032a29192613261219072a9a176a295a17395a2a29192617190
private theorem box5620_5_gram41_checked : box5620_5_gram41.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram40_left = true :=
  Tree.checkToFrom_close_eq box5620_5_gram41_run (by decide +kernel)

private def box5620_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram40_right.bind (run row5620Orientation.signs 2 0x82918194))).map Grid.toRows)
private def box5620_5_gram42_run0 : Option (Grid 12) := box5620_5_gram42_run0Rows.map Grid.ofRows
private theorem box5620_5_gram42_run0_eq : (box5620_5_gram40_right.bind (run row5620Orientation.signs 2 0x82918194)) = box5620_5_gram42_run0 := by decide +kernel

private theorem box5620_5_gram42_run : box5620_5_gram40_right.bind (run row5620Orientation.signs 2 0x82918194) = box5620_5_gram42_run0 :=
  box5620_5_gram42_run0_eq

private def box5620_5_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram42_run0 0 0 3 9 (-147807557351217) false).map Grid.toRows)
private def box5620_5_gram42_left : Option (Grid 12) := box5620_5_gram42_leftRows.map Grid.ofRows
private theorem box5620_5_gram42_left_eq : splitChild? row5620Orientation.signs box5620_5_gram42_run0 0 0 3 9 (-147807557351217) false = box5620_5_gram42_left := by decide +kernel

private def box5620_5_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_5_gram42_run0 0 0 3 9 (-147807557351217) true).map Grid.toRows)
private def box5620_5_gram42_right : Option (Grid 12) := box5620_5_gram42_rightRows.map Grid.ofRows
private theorem box5620_5_gram42_right_eq : splitChild? row5620Orientation.signs box5620_5_gram42_run0 0 0 3 9 (-147807557351217) true = box5620_5_gram42_right := by decide +kernel

private def box5620_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram42_left.bind (run row5620Orientation.signs 8 0x42b7b2a572a5a2957293b483ba4395a2a4927492a2914291432175904290219072a9b38783969286a295219487b387937293b483428395a250626032a29182913261984181303210b387a176a29587937163804395a28062a2918291429140919261803142902190a3978396a17681947693a19390639843439140919031))).map Grid.toRows)
private def box5620_5_gram43_run0 : Option (Grid 12) := box5620_5_gram43_run0Rows.map Grid.ofRows
private theorem box5620_5_gram43_run0_eq : (box5620_5_gram42_left.bind (run row5620Orientation.signs 8 0x42b7b2a572a5a2957293b483ba4395a2a4927492a2914291432175904290219072a9b38783969286a295219487b387937293b483428395a250626032a29182913261984181303210b387a176a29587937163804395a28062a2918291429140919261803142902190a3978396a17681947693a19390639843439140919031)) = box5620_5_gram43_run0 := by decide +kernel

private def box5620_5_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram43_run0.bind (run row5620Orientation.signs 8 0x42b7b2a572a5a2957293b483ba4395a2a4927492a2914291432175904290219072a9b38783969286a295219487b387937293b483428395a250626032a29182913261984181303210b387a176a29587937163804395a28062a2918291429140919261803142902190a3978396a176))).map Grid.toRows)
private def box5620_5_gram43_run8 : Option (Grid 12) := box5620_5_gram43_run8Rows.map Grid.ofRows
private theorem box5620_5_gram43_run8_eq : (box5620_5_gram43_run0.bind (run row5620Orientation.signs 8 0x42b7b2a572a5a2957293b483ba4395a2a4927492a2914291432175904290219072a9b38783969286a295219487b387937293b483428395a250626032a29182913261984181303210b387a176a29587937163804395a28062a2918291429140919261803142902190a3978396a176)) = box5620_5_gram43_run8 := by decide +kernel

private def box5620_5_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram43_run8.bind (run row5620Orientation.signs 8 0x42b7b2a572a5a2957293b483ba4395a2a4927492a2914291432175904290219072a9b38783969286a295219487b387937293b483428395a250626032a29182913261984181303210b387a176a29587937163804395a28062a29182914291))).map Grid.toRows)
private def box5620_5_gram43_run16 : Option (Grid 12) := box5620_5_gram43_run16Rows.map Grid.ofRows
private theorem box5620_5_gram43_run16_eq : (box5620_5_gram43_run8.bind (run row5620Orientation.signs 8 0x42b7b2a572a5a2957293b483ba4395a2a4927492a2914291432175904290219072a9b38783969286a295219487b387937293b483428395a250626032a29182913261984181303210b387a176a29587937163804395a28062a29182914291)) = box5620_5_gram43_run16 := by decide +kernel

private def box5620_5_gram43_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram43_run16.bind (run row5620Orientation.signs 8 0x42b7b2a572a5a2957293b483ba4395a2a4927492a2914291432175904290219072a9b38783969286a295219487b387937293b483428395a250626032a29182913261984181303210b387a176a295))).map Grid.toRows)
private def box5620_5_gram43_run24 : Option (Grid 12) := box5620_5_gram43_run24Rows.map Grid.ofRows
private theorem box5620_5_gram43_run24_eq : (box5620_5_gram43_run16.bind (run row5620Orientation.signs 8 0x42b7b2a572a5a2957293b483ba4395a2a4927492a2914291432175904290219072a9b38783969286a295219487b387937293b483428395a250626032a29182913261984181303210b387a176a295)) = box5620_5_gram43_run24 := by decide +kernel

private def box5620_5_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram43_run24.bind (run row5620Orientation.signs 8 0x42b7b2a572a5a2957293b483ba4395a2a4927492a2914291432175904290219072a9b38783969286a295219487b387937293b483428395a250626032a291))).map Grid.toRows)
private def box5620_5_gram43_run32 : Option (Grid 12) := box5620_5_gram43_run32Rows.map Grid.ofRows
private theorem box5620_5_gram43_run32_eq : (box5620_5_gram43_run24.bind (run row5620Orientation.signs 8 0x42b7b2a572a5a2957293b483ba4395a2a4927492a2914291432175904290219072a9b38783969286a295219487b387937293b483428395a250626032a291)) = box5620_5_gram43_run32 := by decide +kernel

private def box5620_5_gram43_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram43_run32.bind (run row5620Orientation.signs 8 0x42b7b2a572a5a2957293b483ba4395a2a4927492a2914291432175904290219072a9b38783969286a295219487b3))).map Grid.toRows)
private def box5620_5_gram43_run40 : Option (Grid 12) := box5620_5_gram43_run40Rows.map Grid.ofRows
private theorem box5620_5_gram43_run40_eq : (box5620_5_gram43_run32.bind (run row5620Orientation.signs 8 0x42b7b2a572a5a2957293b483ba4395a2a4927492a2914291432175904290219072a9b38783969286a295219487b3)) = box5620_5_gram43_run40 := by decide +kernel

private def box5620_5_gram43_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram43_run40.bind (run row5620Orientation.signs 8 0x42b7b2a572a5a2957293b483ba4395a2a4927492a2914291432175904290))).map Grid.toRows)
private def box5620_5_gram43_run48 : Option (Grid 12) := box5620_5_gram43_run48Rows.map Grid.ofRows
private theorem box5620_5_gram43_run48_eq : (box5620_5_gram43_run40.bind (run row5620Orientation.signs 8 0x42b7b2a572a5a2957293b483ba4395a2a4927492a2914291432175904290)) = box5620_5_gram43_run48 := by decide +kernel

private def box5620_5_gram43_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram43_run48.bind (run row5620Orientation.signs 7 0x42b7b2a572a5a2957293b483ba43))).map Grid.toRows)
private def box5620_5_gram43_run56 : Option (Grid 12) := box5620_5_gram43_run56Rows.map Grid.ofRows
private theorem box5620_5_gram43_run56_eq : (box5620_5_gram43_run48.bind (run row5620Orientation.signs 7 0x42b7b2a572a5a2957293b483ba43)) = box5620_5_gram43_run56 := by decide +kernel

private theorem box5620_5_gram43_run : box5620_5_gram42_left.bind (run row5620Orientation.signs 63 0x42b7b2a572a5a2957293b483ba4395a2a4927492a2914291432175904290219072a9b38783969286a295219487b387937293b483428395a250626032a29182913261984181303210b387a176a29587937163804395a28062a2918291429140919261803142902190a3978396a17681947693a19390639843439140919031) = box5620_5_gram43_run56 :=
  run_from_eq row5620Orientation.signs 8 55 0x42b7b2a572a5a2957293b483ba4395a2a4927492a2914291432175904290219072a9b38783969286a295219487b387937293b483428395a250626032a29182913261984181303210b387a176a29587937163804395a28062a2918291429140919261803142902190a3978396a17681947693a19390639843439140919031 box5620_5_gram43_run0_eq (run_from_eq row5620Orientation.signs 8 47 0x42b7b2a572a5a2957293b483ba4395a2a4927492a2914291432175904290219072a9b38783969286a295219487b387937293b483428395a250626032a29182913261984181303210b387a176a29587937163804395a28062a2918291429140919261803142902190a3978396a176 box5620_5_gram43_run8_eq (run_from_eq row5620Orientation.signs 8 39 0x42b7b2a572a5a2957293b483ba4395a2a4927492a2914291432175904290219072a9b38783969286a295219487b387937293b483428395a250626032a29182913261984181303210b387a176a29587937163804395a28062a29182914291 box5620_5_gram43_run16_eq (run_from_eq row5620Orientation.signs 8 31 0x42b7b2a572a5a2957293b483ba4395a2a4927492a2914291432175904290219072a9b38783969286a295219487b387937293b483428395a250626032a29182913261984181303210b387a176a295 box5620_5_gram43_run24_eq (run_from_eq row5620Orientation.signs 8 23 0x42b7b2a572a5a2957293b483ba4395a2a4927492a2914291432175904290219072a9b38783969286a295219487b387937293b483428395a250626032a291 box5620_5_gram43_run32_eq (run_from_eq row5620Orientation.signs 8 15 0x42b7b2a572a5a2957293b483ba4395a2a4927492a2914291432175904290219072a9b38783969286a295219487b3 box5620_5_gram43_run40_eq (run_from_eq row5620Orientation.signs 8 7 0x42b7b2a572a5a2957293b483ba4395a2a4927492a2914291432175904290 box5620_5_gram43_run48_eq (box5620_5_gram43_run56_eq)))))))

def box5620_5_gram43 : Tree 12 := .close 63 0x42b7b2a572a5a2957293b483ba4395a2a4927492a2914291432175904290219072a9b38783969286a295219487b387937293b483428395a250626032a29182913261984181303210b387a176a29587937163804395a28062a2918291429140919261803142902190a3978396a17681947693a19390639843439140919031
private theorem box5620_5_gram43_checked : box5620_5_gram43.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram42_left = true :=
  Tree.checkToFrom_close_eq box5620_5_gram43_run (by decide +kernel)

private def box5620_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram42_right.bind (run row5620Orientation.signs 8 0x321032a992862186a295819495a2a29198419821813021303210839632969286a295819495a280629832a132a29182919261984180312130321083963296a1768194716381629832829192612130a697a3973296819476939832))).map Grid.toRows)
private def box5620_5_gram44_run0 : Option (Grid 12) := box5620_5_gram44_run0Rows.map Grid.ofRows
private theorem box5620_5_gram44_run0_eq : (box5620_5_gram42_right.bind (run row5620Orientation.signs 8 0x321032a992862186a295819495a2a29198419821813021303210839632969286a295819495a280629832a132a29182919261984180312130321083963296a1768194716381629832829192612130a697a3973296819476939832)) = box5620_5_gram44_run0 := by decide +kernel

private def box5620_5_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram44_run0.bind (run row5620Orientation.signs 8 0x321032a992862186a295819495a2a29198419821813021303210839632969286a295819495a280629832a132a29182919261984180312130321083963296a17681947163816298328291))).map Grid.toRows)
private def box5620_5_gram44_run8 : Option (Grid 12) := box5620_5_gram44_run8Rows.map Grid.ofRows
private theorem box5620_5_gram44_run8_eq : (box5620_5_gram44_run0.bind (run row5620Orientation.signs 8 0x321032a992862186a295819495a2a29198419821813021303210839632969286a295819495a280629832a132a29182919261984180312130321083963296a17681947163816298328291)) = box5620_5_gram44_run8 := by decide +kernel

private def box5620_5_gram44_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram44_run8.bind (run row5620Orientation.signs 8 0x321032a992862186a295819495a2a29198419821813021303210839632969286a295819495a280629832a132a291829192619841803121303210))).map Grid.toRows)
private def box5620_5_gram44_run16 : Option (Grid 12) := box5620_5_gram44_run16Rows.map Grid.ofRows
private theorem box5620_5_gram44_run16_eq : (box5620_5_gram44_run8.bind (run row5620Orientation.signs 8 0x321032a992862186a295819495a2a29198419821813021303210839632969286a295819495a280629832a132a291829192619841803121303210)) = box5620_5_gram44_run16 := by decide +kernel

private def box5620_5_gram44_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram44_run16.bind (run row5620Orientation.signs 8 0x321032a992862186a295819495a2a29198419821813021303210839632969286a295819495a280629832))).map Grid.toRows)
private def box5620_5_gram44_run24 : Option (Grid 12) := box5620_5_gram44_run24Rows.map Grid.ofRows
private theorem box5620_5_gram44_run24_eq : (box5620_5_gram44_run16.bind (run row5620Orientation.signs 8 0x321032a992862186a295819495a2a29198419821813021303210839632969286a295819495a280629832)) = box5620_5_gram44_run24 := by decide +kernel

private def box5620_5_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram44_run24.bind (run row5620Orientation.signs 8 0x321032a992862186a295819495a2a29198419821813021303210))).map Grid.toRows)
private def box5620_5_gram44_run32 : Option (Grid 12) := box5620_5_gram44_run32Rows.map Grid.ofRows
private theorem box5620_5_gram44_run32_eq : (box5620_5_gram44_run24.bind (run row5620Orientation.signs 8 0x321032a992862186a295819495a2a29198419821813021303210)) = box5620_5_gram44_run32 := by decide +kernel

private def box5620_5_gram44_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram44_run32.bind (run row5620Orientation.signs 5 0x321032a992862186a295))).map Grid.toRows)
private def box5620_5_gram44_run40 : Option (Grid 12) := box5620_5_gram44_run40Rows.map Grid.ofRows
private theorem box5620_5_gram44_run40_eq : (box5620_5_gram44_run32.bind (run row5620Orientation.signs 5 0x321032a992862186a295)) = box5620_5_gram44_run40 := by decide +kernel

private theorem box5620_5_gram44_run : box5620_5_gram42_right.bind (run row5620Orientation.signs 45 0x321032a992862186a295819495a2a29198419821813021303210839632969286a295819495a280629832a132a29182919261984180312130321083963296a1768194716381629832829192612130a697a3973296819476939832) = box5620_5_gram44_run40 :=
  run_from_eq row5620Orientation.signs 8 37 0x321032a992862186a295819495a2a29198419821813021303210839632969286a295819495a280629832a132a29182919261984180312130321083963296a1768194716381629832829192612130a697a3973296819476939832 box5620_5_gram44_run0_eq (run_from_eq row5620Orientation.signs 8 29 0x321032a992862186a295819495a2a29198419821813021303210839632969286a295819495a280629832a132a29182919261984180312130321083963296a17681947163816298328291 box5620_5_gram44_run8_eq (run_from_eq row5620Orientation.signs 8 21 0x321032a992862186a295819495a2a29198419821813021303210839632969286a295819495a280629832a132a291829192619841803121303210 box5620_5_gram44_run16_eq (run_from_eq row5620Orientation.signs 8 13 0x321032a992862186a295819495a2a29198419821813021303210839632969286a295819495a280629832 box5620_5_gram44_run24_eq (run_from_eq row5620Orientation.signs 8 5 0x321032a992862186a295819495a2a29198419821813021303210 box5620_5_gram44_run32_eq (box5620_5_gram44_run40_eq)))))

def box5620_5_gram44 : Tree 12 := .close 45 0x321032a992862186a295819495a2a29198419821813021303210839632969286a295819495a280629832a132a29182919261984180312130321083963296a1768194716381629832829192612130a697a3973296819476939832
private theorem box5620_5_gram44_checked : box5620_5_gram44.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram42_right = true :=
  Tree.checkToFrom_close_eq box5620_5_gram44_run (by decide +kernel)

def box5620_5_gram42 : Tree 12 := .split 2 0x82918194 3 9 (-147807557351217) box5620_5_gram43 box5620_5_gram44
private theorem box5620_5_gram42_checked : box5620_5_gram42.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram40_right = true :=
  Tree.checkToFrom_split_eq box5620_5_gram42_run box5620_5_gram42_left_eq box5620_5_gram42_right_eq box5620_5_gram43_checked box5620_5_gram44_checked

def box5620_5_gram40 : Tree 12 := .split 15 0xa29595a27431a176a295a293a1737163a06395a2a697a397a29776937293 1 9 (40740475077922) box5620_5_gram41 box5620_5_gram42
private theorem box5620_5_gram40_checked : box5620_5_gram40.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram34_right = true :=
  Tree.checkToFrom_split_eq box5620_5_gram40_run box5620_5_gram40_left_eq box5620_5_gram40_right_eq box5620_5_gram41_checked box5620_5_gram42_checked

def box5620_5_gram34 : Tree 12 := .split 1 0x9063 7 9 (-135871644451701) box5620_5_gram35 box5620_5_gram40
private theorem box5620_5_gram34_checked : box5620_5_gram34.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram26_right = true :=
  Tree.checkToFrom_split_eq box5620_5_gram34_run box5620_5_gram34_left_eq box5620_5_gram34_right_eq box5620_5_gram35_checked box5620_5_gram40_checked

def box5620_5_gram26 : Tree 12 := .split 0 0x0 3 9 (-167206537760848) box5620_5_gram27 box5620_5_gram34
private theorem box5620_5_gram26_checked : box5620_5_gram26.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram25_left = true :=
  Tree.checkToFrom_split_eq box5620_5_gram26_run box5620_5_gram26_left_eq box5620_5_gram26_right_eq box5620_5_gram27_checked box5620_5_gram34_checked

private def box5620_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram25_right.bind (run row5620Orientation.signs 7 0x3120218681949821816282918194))).map Grid.toRows)
private def box5620_5_gram45_run0 : Option (Grid 12) := box5620_5_gram45_run0Rows.map Grid.ofRows
private theorem box5620_5_gram45_run0_eq : (box5620_5_gram25_right.bind (run row5620Orientation.signs 7 0x3120218681949821816282918194)) = box5620_5_gram45_run0 := by decide +kernel

private theorem box5620_5_gram45_run : box5620_5_gram25_right.bind (run row5620Orientation.signs 7 0x3120218681949821816282918194) = box5620_5_gram45_run0 :=
  box5620_5_gram45_run0_eq

def box5620_5_gram45 : Tree 12 := .close 7 0x3120218681949821816282918194
private theorem box5620_5_gram45_checked : box5620_5_gram45.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram25_right = true :=
  Tree.checkToFrom_close_eq box5620_5_gram45_run (by decide +kernel)

def box5620_5_gram25 : Tree 12 := .split 1 0x7263 1 9 (62497395918159) box5620_5_gram26 box5620_5_gram45
private theorem box5620_5_gram25_checked : box5620_5_gram25.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box5620_5_gram25_run box5620_5_gram25_left_eq box5620_5_gram25_right_eq box5620_5_gram26_checked box5620_5_gram45_checked

def box5620_5_gram3 : Tree 12 := .split 1 0x9843 7 9 (-159249262494504) box5620_5_gram4 box5620_5_gram25
private theorem box5620_5_gram3_checked : box5620_5_gram3.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box5620_5_gram3_run box5620_5_gram3_left_eq box5620_5_gram3_right_eq box5620_5_gram4_checked box5620_5_gram25_checked

private def box5620_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram2_right.bind (run row5620Orientation.signs 8 0x91848162983291323291826198419231823121303210839681949184816298329132932121303210819491848293816298329321213032968293))).map Grid.toRows)
private def box5620_5_gram46_run0 : Option (Grid 12) := box5620_5_gram46_run0Rows.map Grid.ofRows
private theorem box5620_5_gram46_run0_eq : (box5620_5_gram2_right.bind (run row5620Orientation.signs 8 0x91848162983291323291826198419231823121303210839681949184816298329132932121303210819491848293816298329321213032968293)) = box5620_5_gram46_run0 := by decide +kernel

private def box5620_5_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram46_run0.bind (run row5620Orientation.signs 8 0x918481629832913232918261984192318231213032108396819491848162983291329321213032108194))).map Grid.toRows)
private def box5620_5_gram46_run8 : Option (Grid 12) := box5620_5_gram46_run8Rows.map Grid.ofRows
private theorem box5620_5_gram46_run8_eq : (box5620_5_gram46_run0.bind (run row5620Orientation.signs 8 0x918481629832913232918261984192318231213032108396819491848162983291329321213032108194)) = box5620_5_gram46_run8 := by decide +kernel

private def box5620_5_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram46_run8.bind (run row5620Orientation.signs 8 0x9184816298329132329182619841923182312130321083968194))).map Grid.toRows)
private def box5620_5_gram46_run16 : Option (Grid 12) := box5620_5_gram46_run16Rows.map Grid.ofRows
private theorem box5620_5_gram46_run16_eq : (box5620_5_gram46_run8.bind (run row5620Orientation.signs 8 0x9184816298329132329182619841923182312130321083968194)) = box5620_5_gram46_run16 := by decide +kernel

private def box5620_5_gram46_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram46_run16.bind (run row5620Orientation.signs 5 0x91848162983291323291))).map Grid.toRows)
private def box5620_5_gram46_run24 : Option (Grid 12) := box5620_5_gram46_run24Rows.map Grid.ofRows
private theorem box5620_5_gram46_run24_eq : (box5620_5_gram46_run16.bind (run row5620Orientation.signs 5 0x91848162983291323291)) = box5620_5_gram46_run24 := by decide +kernel

private theorem box5620_5_gram46_run : box5620_5_gram2_right.bind (run row5620Orientation.signs 29 0x91848162983291323291826198419231823121303210839681949184816298329132932121303210819491848293816298329321213032968293) = box5620_5_gram46_run24 :=
  run_from_eq row5620Orientation.signs 8 21 0x91848162983291323291826198419231823121303210839681949184816298329132932121303210819491848293816298329321213032968293 box5620_5_gram46_run0_eq (run_from_eq row5620Orientation.signs 8 13 0x918481629832913232918261984192318231213032108396819491848162983291329321213032108194 box5620_5_gram46_run8_eq (run_from_eq row5620Orientation.signs 8 5 0x9184816298329132329182619841923182312130321083968194 box5620_5_gram46_run16_eq (box5620_5_gram46_run24_eq)))

def box5620_5_gram46 : Tree 12 := .close 29 0x91848162983291323291826198419231823121303210839681949184816298329132932121303210819491848293816298329321213032968293
private theorem box5620_5_gram46_checked : box5620_5_gram46.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box5620_5_gram46_run (by decide +kernel)

def box5620_5_gram2 : Tree 12 := .split 0 0x0 3 9 (-128408576941585) box5620_5_gram3 box5620_5_gram46
private theorem box5620_5_gram2_checked : box5620_5_gram2.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box5620_5_gram2_run box5620_5_gram2_left_eq box5620_5_gram2_right_eq box5620_5_gram3_checked box5620_5_gram46_checked

private def box5620_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_5_gram1_right.bind (run row5620Orientation.signs 5 0x21868194829398329321))).map Grid.toRows)
private def box5620_5_gram47_run0 : Option (Grid 12) := box5620_5_gram47_run0Rows.map Grid.ofRows
private theorem box5620_5_gram47_run0_eq : (box5620_5_gram1_right.bind (run row5620Orientation.signs 5 0x21868194829398329321)) = box5620_5_gram47_run0 := by decide +kernel

private theorem box5620_5_gram47_run : box5620_5_gram1_right.bind (run row5620Orientation.signs 5 0x21868194829398329321) = box5620_5_gram47_run0 :=
  box5620_5_gram47_run0_eq

def box5620_5_gram47 : Tree 12 := .close 5 0x21868194829398329321
private theorem box5620_5_gram47_checked : box5620_5_gram47.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box5620_5_gram47_run (by decide +kernel)

def box5620_5_gram1 : Tree 12 := .split 18 0x506260323210916221303261321021303210326121303210326121303210326121303210 1 9 (106011237598633) box5620_5_gram2 box5620_5_gram47
theorem box5620_5_gram1_checked : box5620_5_gram1.checkToFrom row5620Orientation.signs (fun _ => false) box5620_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box5620_5_gram1_run box5620_5_gram1_left_eq box5620_5_gram1_right_eq box5620_5_gram2_checked box5620_5_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
