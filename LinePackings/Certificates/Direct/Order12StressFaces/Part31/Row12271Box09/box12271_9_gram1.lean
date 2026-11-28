module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box09.Bounds

/-! # Gram checks for row 12271 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12271_9_gram1_run : box12271_9_gram0_left.bind (run row12271Orientation.signs 0 0x0) = box12271_9_gram0_left :=
  run_from_zero row12271Orientation.signs 0 box12271_9_gram0_left

private def box12271_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram0_left 0 0 0 11 (-79213883625148) false).map Grid.toRows)
private def box12271_9_gram1_left : Option (Grid 12) := box12271_9_gram1_leftRows.map Grid.ofRows
private theorem box12271_9_gram1_left_eq : splitChild? row12271Orientation.signs box12271_9_gram0_left 0 0 0 11 (-79213883625148) false = box12271_9_gram1_left := by decide +kernel

private def box12271_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram0_left 0 0 0 11 (-79213883625148) true).map Grid.toRows)
private def box12271_9_gram1_right : Option (Grid 12) := box12271_9_gram1_rightRows.map Grid.ofRows
private theorem box12271_9_gram1_right_eq : splitChild? row12271Orientation.signs box12271_9_gram0_left 0 0 0 11 (-79213883625148) true = box12271_9_gram1_right := by decide +kernel

private theorem box12271_9_gram2_run : box12271_9_gram1_left.bind (run row12271Orientation.signs 0 0x0) = box12271_9_gram1_left :=
  run_from_zero row12271Orientation.signs 0 box12271_9_gram1_left

private def box12271_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram1_left 0 0 3 11 (-141208855377646) false).map Grid.toRows)
private def box12271_9_gram2_left : Option (Grid 12) := box12271_9_gram2_leftRows.map Grid.ofRows
private theorem box12271_9_gram2_left_eq : splitChild? row12271Orientation.signs box12271_9_gram1_left 0 0 3 11 (-141208855377646) false = box12271_9_gram2_left := by decide +kernel

private def box12271_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram1_left 0 0 3 11 (-141208855377646) true).map Grid.toRows)
private def box12271_9_gram2_right : Option (Grid 12) := box12271_9_gram2_rightRows.map Grid.ofRows
private theorem box12271_9_gram2_right_eq : splitChild? row12271Orientation.signs box12271_9_gram1_left 0 0 3 11 (-141208855377646) true = box12271_9_gram2_right := by decide +kernel

private def box12271_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram2_left.bind (run row12271Orientation.signs 2 0xb183b073))).map Grid.toRows)
private def box12271_9_gram3_run0 : Option (Grid 12) := box12271_9_gram3_run0Rows.map Grid.ofRows
private theorem box12271_9_gram3_run0_eq : (box12271_9_gram2_left.bind (run row12271Orientation.signs 2 0xb183b073)) = box12271_9_gram3_run0 := by decide +kernel

private theorem box12271_9_gram3_run : box12271_9_gram2_left.bind (run row12271Orientation.signs 2 0xb183b073) = box12271_9_gram3_run0 :=
  box12271_9_gram3_run0_eq

private def box12271_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram3_run0 0 0 0 11 (-125457869647959) false).map Grid.toRows)
private def box12271_9_gram3_left : Option (Grid 12) := box12271_9_gram3_leftRows.map Grid.ofRows
private theorem box12271_9_gram3_left_eq : splitChild? row12271Orientation.signs box12271_9_gram3_run0 0 0 0 11 (-125457869647959) false = box12271_9_gram3_left := by decide +kernel

private def box12271_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram3_run0 0 0 0 11 (-125457869647959) true).map Grid.toRows)
private def box12271_9_gram3_right : Option (Grid 12) := box12271_9_gram3_rightRows.map Grid.ofRows
private theorem box12271_9_gram3_right_eq : splitChild? row12271Orientation.signs box12271_9_gram3_run0 0 0 0 11 (-125457869647959) true = box12271_9_gram3_right := by decide +kernel

private def box12271_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram3_left.bind (run row12271Orientation.signs 5 0xb073705350b2b210b130))).map Grid.toRows)
private def box12271_9_gram4_run0 : Option (Grid 12) := box12271_9_gram4_run0Rows.map Grid.ofRows
private theorem box12271_9_gram4_run0_eq : (box12271_9_gram3_left.bind (run row12271Orientation.signs 5 0xb073705350b2b210b130)) = box12271_9_gram4_run0 := by decide +kernel

private theorem box12271_9_gram4_run : box12271_9_gram3_left.bind (run row12271Orientation.signs 5 0xb073705350b2b210b130) = box12271_9_gram4_run0 :=
  box12271_9_gram4_run0_eq

def box12271_9_gram4 : Tree 12 := .close 5 0xb073705350b2b210b130
private theorem box12271_9_gram4_checked : box12271_9_gram4.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box12271_9_gram4_run (by decide +kernel)

private def box12271_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram3_right.bind (run row12271Orientation.signs 3 0x50b2b210b130))).map Grid.toRows)
private def box12271_9_gram5_run0 : Option (Grid 12) := box12271_9_gram5_run0Rows.map Grid.ofRows
private theorem box12271_9_gram5_run0_eq : (box12271_9_gram3_right.bind (run row12271Orientation.signs 3 0x50b2b210b130)) = box12271_9_gram5_run0 := by decide +kernel

private theorem box12271_9_gram5_run : box12271_9_gram3_right.bind (run row12271Orientation.signs 3 0x50b2b210b130) = box12271_9_gram5_run0 :=
  box12271_9_gram5_run0_eq

private def box12271_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram5_run0 0 0 3 11 (-174345548792744) false).map Grid.toRows)
private def box12271_9_gram5_left : Option (Grid 12) := box12271_9_gram5_leftRows.map Grid.ofRows
private theorem box12271_9_gram5_left_eq : splitChild? row12271Orientation.signs box12271_9_gram5_run0 0 0 3 11 (-174345548792744) false = box12271_9_gram5_left := by decide +kernel

private def box12271_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram5_run0 0 0 3 11 (-174345548792744) true).map Grid.toRows)
private def box12271_9_gram5_right : Option (Grid 12) := box12271_9_gram5_rightRows.map Grid.ofRows
private theorem box12271_9_gram5_right_eq : splitChild? row12271Orientation.signs box12271_9_gram5_run0 0 0 3 11 (-174345548792744) true = box12271_9_gram5_right := by decide +kernel

private def box12271_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram5_left.bind (run row12271Orientation.signs 19 0xb83080b580a3b073a0735073705350b2b25070b8b073507370838753a04153b8a3b7a1b787b3))).map Grid.toRows)
private def box12271_9_gram6_run0 : Option (Grid 12) := box12271_9_gram6_run0Rows.map Grid.ofRows
private theorem box12271_9_gram6_run0_eq : (box12271_9_gram5_left.bind (run row12271Orientation.signs 19 0xb83080b580a3b073a0735073705350b2b25070b8b073507370838753a04153b8a3b7a1b787b3)) = box12271_9_gram6_run0 := by decide +kernel

private theorem box12271_9_gram6_run : box12271_9_gram5_left.bind (run row12271Orientation.signs 19 0xb83080b580a3b073a0735073705350b2b25070b8b073507370838753a04153b8a3b7a1b787b3) = box12271_9_gram6_run0 :=
  box12271_9_gram6_run0_eq

def box12271_9_gram6 : Tree 12 := .close 19 0xb83080b580a3b073a0735073705350b2b25070b8b073507370838753a04153b8a3b7a1b787b3
private theorem box12271_9_gram6_checked : box12271_9_gram6.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box12271_9_gram6_run (by decide +kernel)

private def box12271_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram5_right.bind (run row12271Orientation.signs 9 0x73b070b8b0738753708153b887b381b0b130))).map Grid.toRows)
private def box12271_9_gram7_run0 : Option (Grid 12) := box12271_9_gram7_run0Rows.map Grid.ofRows
private theorem box12271_9_gram7_run0_eq : (box12271_9_gram5_right.bind (run row12271Orientation.signs 9 0x73b070b8b0738753708153b887b381b0b130)) = box12271_9_gram7_run0 := by decide +kernel

private theorem box12271_9_gram7_run : box12271_9_gram5_right.bind (run row12271Orientation.signs 9 0x73b070b8b0738753708153b887b381b0b130) = box12271_9_gram7_run0 :=
  box12271_9_gram7_run0_eq

def box12271_9_gram7 : Tree 12 := .close 9 0x73b070b8b0738753708153b887b381b0b130
private theorem box12271_9_gram7_checked : box12271_9_gram7.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box12271_9_gram7_run (by decide +kernel)

def box12271_9_gram5 : Tree 12 := .split 3 0x50b2b210b130 3 11 (-174345548792744) box12271_9_gram6 box12271_9_gram7
private theorem box12271_9_gram5_checked : box12271_9_gram5.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box12271_9_gram5_run box12271_9_gram5_left_eq box12271_9_gram5_right_eq box12271_9_gram6_checked box12271_9_gram7_checked

def box12271_9_gram3 : Tree 12 := .split 2 0xb183b073 0 11 (-125457869647959) box12271_9_gram4 box12271_9_gram5
private theorem box12271_9_gram3_checked : box12271_9_gram3.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box12271_9_gram3_run box12271_9_gram3_left_eq box12271_9_gram3_right_eq box12271_9_gram4_checked box12271_9_gram5_checked

private def box12271_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram2_right.bind (run row12271Orientation.signs 25 0x7063705363b250b27062b630b320321053b860b3b253725360b22130b320b210321053b821b0b380b13063b863b7b083b173))).map Grid.toRows)
private def box12271_9_gram8_run0 : Option (Grid 12) := box12271_9_gram8_run0Rows.map Grid.ofRows
private theorem box12271_9_gram8_run0_eq : (box12271_9_gram2_right.bind (run row12271Orientation.signs 25 0x7063705363b250b27062b630b320321053b860b3b253725360b22130b320b210321053b821b0b380b13063b863b7b083b173)) = box12271_9_gram8_run0 := by decide +kernel

private theorem box12271_9_gram8_run : box12271_9_gram2_right.bind (run row12271Orientation.signs 25 0x7063705363b250b27062b630b320321053b860b3b253725360b22130b320b210321053b821b0b380b13063b863b7b083b173) = box12271_9_gram8_run0 :=
  box12271_9_gram8_run0_eq

def box12271_9_gram8 : Tree 12 := .close 25 0x7063705363b250b27062b630b320321053b860b3b253725360b22130b320b210321053b821b0b380b13063b863b7b083b173
private theorem box12271_9_gram8_checked : box12271_9_gram8.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box12271_9_gram8_run (by decide +kernel)

def box12271_9_gram2 : Tree 12 := .split 0 0x0 3 11 (-141208855377646) box12271_9_gram3 box12271_9_gram8
private theorem box12271_9_gram2_checked : box12271_9_gram2.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box12271_9_gram2_run box12271_9_gram2_left_eq box12271_9_gram2_right_eq box12271_9_gram3_checked box12271_9_gram8_checked

private theorem box12271_9_gram9_run : box12271_9_gram1_right.bind (run row12271Orientation.signs 0 0x0) = box12271_9_gram1_right :=
  run_from_zero row12271Orientation.signs 0 box12271_9_gram1_right

private def box12271_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram1_right 0 0 3 11 (-130003205782059) false).map Grid.toRows)
private def box12271_9_gram9_left : Option (Grid 12) := box12271_9_gram9_leftRows.map Grid.ofRows
private theorem box12271_9_gram9_left_eq : splitChild? row12271Orientation.signs box12271_9_gram1_right 0 0 3 11 (-130003205782059) false = box12271_9_gram9_left := by decide +kernel

private def box12271_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram1_right 0 0 3 11 (-130003205782059) true).map Grid.toRows)
private def box12271_9_gram9_right : Option (Grid 12) := box12271_9_gram9_rightRows.map Grid.ofRows
private theorem box12271_9_gram9_right_eq : splitChild? row12271Orientation.signs box12271_9_gram1_right 0 0 3 11 (-130003205782059) true = box12271_9_gram9_right := by decide +kernel

private def box12271_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram9_left.bind (run row12271Orientation.signs 1 0x8753))).map Grid.toRows)
private def box12271_9_gram10_run0 : Option (Grid 12) := box12271_9_gram10_run0Rows.map Grid.ofRows
private theorem box12271_9_gram10_run0_eq : (box12271_9_gram9_left.bind (run row12271Orientation.signs 1 0x8753)) = box12271_9_gram10_run0 := by decide +kernel

private theorem box12271_9_gram10_run : box12271_9_gram9_left.bind (run row12271Orientation.signs 1 0x8753) = box12271_9_gram10_run0 :=
  box12271_9_gram10_run0_eq

private def box12271_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram10_run0 0 0 0 11 (-31431195986317) false).map Grid.toRows)
private def box12271_9_gram10_left : Option (Grid 12) := box12271_9_gram10_leftRows.map Grid.ofRows
private theorem box12271_9_gram10_left_eq : splitChild? row12271Orientation.signs box12271_9_gram10_run0 0 0 0 11 (-31431195986317) false = box12271_9_gram10_left := by decide +kernel

private def box12271_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram10_run0 0 0 0 11 (-31431195986317) true).map Grid.toRows)
private def box12271_9_gram10_right : Option (Grid 12) := box12271_9_gram10_rightRows.map Grid.ofRows
private theorem box12271_9_gram10_right_eq : splitChild? row12271Orientation.signs box12271_9_gram10_run0 0 0 0 11 (-31431195986317) true = box12271_9_gram10_right := by decide +kernel

private def box12271_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram10_left.bind (run row12271Orientation.signs 2 0x50b270b8))).map Grid.toRows)
private def box12271_9_gram11_run0 : Option (Grid 12) := box12271_9_gram11_run0Rows.map Grid.ofRows
private theorem box12271_9_gram11_run0_eq : (box12271_9_gram10_left.bind (run row12271Orientation.signs 2 0x50b270b8)) = box12271_9_gram11_run0 := by decide +kernel

private theorem box12271_9_gram11_run : box12271_9_gram10_left.bind (run row12271Orientation.signs 2 0x50b270b8) = box12271_9_gram11_run0 :=
  box12271_9_gram11_run0_eq

private def box12271_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram11_run0 0 0 3 11 (-168742723994950) false).map Grid.toRows)
private def box12271_9_gram11_left : Option (Grid 12) := box12271_9_gram11_leftRows.map Grid.ofRows
private theorem box12271_9_gram11_left_eq : splitChild? row12271Orientation.signs box12271_9_gram11_run0 0 0 3 11 (-168742723994950) false = box12271_9_gram11_left := by decide +kernel

private def box12271_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram11_run0 0 0 3 11 (-168742723994950) true).map Grid.toRows)
private def box12271_9_gram11_right : Option (Grid 12) := box12271_9_gram11_rightRows.map Grid.ofRows
private theorem box12271_9_gram11_right_eq : splitChild? row12271Orientation.signs box12271_9_gram11_run0 0 0 3 11 (-168742723994950) true = box12271_9_gram11_right := by decide +kernel

private def box12271_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram11_left.bind (run row12271Orientation.signs 16 0xb05282b5507350b2b25050b2a041b25070b8b18381735073875353b8a3b787b3))).map Grid.toRows)
private def box12271_9_gram12_run0 : Option (Grid 12) := box12271_9_gram12_run0Rows.map Grid.ofRows
private theorem box12271_9_gram12_run0_eq : (box12271_9_gram11_left.bind (run row12271Orientation.signs 16 0xb05282b5507350b2b25050b2a041b25070b8b18381735073875353b8a3b787b3)) = box12271_9_gram12_run0 := by decide +kernel

private theorem box12271_9_gram12_run : box12271_9_gram11_left.bind (run row12271Orientation.signs 16 0xb05282b5507350b2b25050b2a041b25070b8b18381735073875353b8a3b787b3) = box12271_9_gram12_run0 :=
  box12271_9_gram12_run0_eq

private def box12271_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram12_run0 0 0 0 11 (-53261176103145) false).map Grid.toRows)
private def box12271_9_gram12_left : Option (Grid 12) := box12271_9_gram12_leftRows.map Grid.ofRows
private theorem box12271_9_gram12_left_eq : splitChild? row12271Orientation.signs box12271_9_gram12_run0 0 0 0 11 (-53261176103145) false = box12271_9_gram12_left := by decide +kernel

private def box12271_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram12_run0 0 0 0 11 (-53261176103145) true).map Grid.toRows)
private def box12271_9_gram12_right : Option (Grid 12) := box12271_9_gram12_rightRows.map Grid.ofRows
private theorem box12271_9_gram12_right_eq : splitChild? row12271Orientation.signs box12271_9_gram12_run0 0 0 0 11 (-53261176103145) true = box12271_9_gram12_right := by decide +kernel

private def box12271_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram12_left.bind (run row12271Orientation.signs 18 0xb28082b5b28580a3a073705350b2b05282b0b250a08782b570b3507350b270b1b250b130))).map Grid.toRows)
private def box12271_9_gram13_run0 : Option (Grid 12) := box12271_9_gram13_run0Rows.map Grid.ofRows
private theorem box12271_9_gram13_run0_eq : (box12271_9_gram12_left.bind (run row12271Orientation.signs 18 0xb28082b5b28580a3a073705350b2b05282b0b250a08782b570b3507350b270b1b250b130)) = box12271_9_gram13_run0 := by decide +kernel

private theorem box12271_9_gram13_run : box12271_9_gram12_left.bind (run row12271Orientation.signs 18 0xb28082b5b28580a3a073705350b2b05282b0b250a08782b570b3507350b270b1b250b130) = box12271_9_gram13_run0 :=
  box12271_9_gram13_run0_eq

def box12271_9_gram13 : Tree 12 := .close 18 0xb28082b5b28580a3a073705350b2b05282b0b250a08782b570b3507350b270b1b250b130
private theorem box12271_9_gram13_checked : box12271_9_gram13.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box12271_9_gram13_run (by decide +kernel)

private def box12271_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram12_right.bind (run row12271Orientation.signs 19 0x321021b932b892b682b5b28591b292b182b02130321032b892b682b5b28582b021b0b250b130))).map Grid.toRows)
private def box12271_9_gram14_run0 : Option (Grid 12) := box12271_9_gram14_run0Rows.map Grid.ofRows
private theorem box12271_9_gram14_run0_eq : (box12271_9_gram12_right.bind (run row12271Orientation.signs 19 0x321021b932b892b682b5b28591b292b182b02130321032b892b682b5b28582b021b0b250b130)) = box12271_9_gram14_run0 := by decide +kernel

private theorem box12271_9_gram14_run : box12271_9_gram12_right.bind (run row12271Orientation.signs 19 0x321021b932b892b682b5b28591b292b182b02130321032b892b682b5b28582b021b0b250b130) = box12271_9_gram14_run0 :=
  box12271_9_gram14_run0_eq

def box12271_9_gram14 : Tree 12 := .close 19 0x321021b932b892b682b5b28591b292b182b02130321032b892b682b5b28582b021b0b250b130
private theorem box12271_9_gram14_checked : box12271_9_gram14.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box12271_9_gram14_run (by decide +kernel)

def box12271_9_gram12 : Tree 12 := .split 16 0xb05282b5507350b2b25050b2a041b25070b8b18381735073875353b8a3b787b3 0 11 (-53261176103145) box12271_9_gram13 box12271_9_gram14
private theorem box12271_9_gram12_checked : box12271_9_gram12.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram11_left = true :=
  Tree.checkToFrom_split_eq box12271_9_gram12_run box12271_9_gram12_left_eq box12271_9_gram12_right_eq box12271_9_gram13_checked box12271_9_gram14_checked

private def box12271_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram11_right.bind (run row12271Orientation.signs 18 0x20b882b5b285b05282b0b25082b5b07380735073875350b2b25053b850b887b370b3b073))).map Grid.toRows)
private def box12271_9_gram15_run0 : Option (Grid 12) := box12271_9_gram15_run0Rows.map Grid.ofRows
private theorem box12271_9_gram15_run0_eq : (box12271_9_gram11_right.bind (run row12271Orientation.signs 18 0x20b882b5b285b05282b0b25082b5b07380735073875350b2b25053b850b887b370b3b073)) = box12271_9_gram15_run0 := by decide +kernel

private theorem box12271_9_gram15_run : box12271_9_gram11_right.bind (run row12271Orientation.signs 18 0x20b882b5b285b05282b0b25082b5b07380735073875350b2b25053b850b887b370b3b073) = box12271_9_gram15_run0 :=
  box12271_9_gram15_run0_eq

def box12271_9_gram15 : Tree 12 := .close 18 0x20b882b5b285b05282b0b25082b5b07380735073875350b2b25053b850b887b370b3b073
private theorem box12271_9_gram15_checked : box12271_9_gram15.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box12271_9_gram15_run (by decide +kernel)

def box12271_9_gram11 : Tree 12 := .split 2 0x50b270b8 3 11 (-168742723994950) box12271_9_gram12 box12271_9_gram15
private theorem box12271_9_gram11_checked : box12271_9_gram11.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box12271_9_gram11_run box12271_9_gram11_left_eq box12271_9_gram11_right_eq box12271_9_gram12_checked box12271_9_gram15_checked

private def box12271_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram10_right.bind (run row12271Orientation.signs 4 0x82b5b25050b250b8))).map Grid.toRows)
private def box12271_9_gram16_run0 : Option (Grid 12) := box12271_9_gram16_run0Rows.map Grid.ofRows
private theorem box12271_9_gram16_run0_eq : (box12271_9_gram10_right.bind (run row12271Orientation.signs 4 0x82b5b25050b250b8)) = box12271_9_gram16_run0 := by decide +kernel

private theorem box12271_9_gram16_run : box12271_9_gram10_right.bind (run row12271Orientation.signs 4 0x82b5b25050b250b8) = box12271_9_gram16_run0 :=
  box12271_9_gram16_run0_eq

private def box12271_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram16_run0 0 0 3 11 (-168742723994950) false).map Grid.toRows)
private def box12271_9_gram16_left : Option (Grid 12) := box12271_9_gram16_leftRows.map Grid.ofRows
private theorem box12271_9_gram16_left_eq : splitChild? row12271Orientation.signs box12271_9_gram16_run0 0 0 3 11 (-168742723994950) false = box12271_9_gram16_left := by decide +kernel

private def box12271_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram16_run0 0 0 3 11 (-168742723994950) true).map Grid.toRows)
private def box12271_9_gram16_right : Option (Grid 12) := box12271_9_gram16_rightRows.map Grid.ofRows
private theorem box12271_9_gram16_right_eq : splitChild? row12271Orientation.signs box12271_9_gram16_run0 0 0 3 11 (-168742723994950) true = box12271_9_gram16_right := by decide +kernel

private def box12271_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram16_left.bind (run row12271Orientation.signs 2 0x817387b3))).map Grid.toRows)
private def box12271_9_gram17_run0 : Option (Grid 12) := box12271_9_gram17_run0Rows.map Grid.ofRows
private theorem box12271_9_gram17_run0_eq : (box12271_9_gram16_left.bind (run row12271Orientation.signs 2 0x817387b3)) = box12271_9_gram17_run0 := by decide +kernel

private theorem box12271_9_gram17_run : box12271_9_gram16_left.bind (run row12271Orientation.signs 2 0x817387b3) = box12271_9_gram17_run0 :=
  box12271_9_gram17_run0_eq

private def box12271_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram17_run0 0 0 0 11 (-7539852166901) false).map Grid.toRows)
private def box12271_9_gram17_left : Option (Grid 12) := box12271_9_gram17_leftRows.map Grid.ofRows
private theorem box12271_9_gram17_left_eq : splitChild? row12271Orientation.signs box12271_9_gram17_run0 0 0 0 11 (-7539852166901) false = box12271_9_gram17_left := by decide +kernel

private def box12271_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram17_run0 0 0 0 11 (-7539852166901) true).map Grid.toRows)
private def box12271_9_gram17_right : Option (Grid 12) := box12271_9_gram17_rightRows.map Grid.ofRows
private theorem box12271_9_gram17_right_eq : splitChild? row12271Orientation.signs box12271_9_gram17_run0 0 0 0 11 (-7539852166901) true = box12271_9_gram17_right := by decide +kernel

private def box12271_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram17_left.bind (run row12271Orientation.signs 22 0x321021b932b892b682b5b28582b02130321032b882b5b28591b282b021b092b682b5b285b18382b0b250b130))).map Grid.toRows)
private def box12271_9_gram18_run0 : Option (Grid 12) := box12271_9_gram18_run0Rows.map Grid.ofRows
private theorem box12271_9_gram18_run0_eq : (box12271_9_gram17_left.bind (run row12271Orientation.signs 22 0x321021b932b892b682b5b28582b02130321032b882b5b28591b282b021b092b682b5b285b18382b0b250b130)) = box12271_9_gram18_run0 := by decide +kernel

private theorem box12271_9_gram18_run : box12271_9_gram17_left.bind (run row12271Orientation.signs 22 0x321021b932b892b682b5b28582b02130321032b882b5b28591b282b021b092b682b5b285b18382b0b250b130) = box12271_9_gram18_run0 :=
  box12271_9_gram18_run0_eq

def box12271_9_gram18 : Tree 12 := .close 22 0x321021b932b892b682b5b28582b02130321032b882b5b28591b282b021b092b682b5b285b18382b0b250b130
private theorem box12271_9_gram18_checked : box12271_9_gram18.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box12271_9_gram18_run (by decide +kernel)

private def box12271_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram17_right.bind (run row12271Orientation.signs 18 0x312021b932b892b682b5b28591b282b021b0b12082b5b28582b082b5b28582b0b250b130))).map Grid.toRows)
private def box12271_9_gram19_run0 : Option (Grid 12) := box12271_9_gram19_run0Rows.map Grid.ofRows
private theorem box12271_9_gram19_run0_eq : (box12271_9_gram17_right.bind (run row12271Orientation.signs 18 0x312021b932b892b682b5b28591b282b021b0b12082b5b28582b082b5b28582b0b250b130)) = box12271_9_gram19_run0 := by decide +kernel

private theorem box12271_9_gram19_run : box12271_9_gram17_right.bind (run row12271Orientation.signs 18 0x312021b932b892b682b5b28591b282b021b0b12082b5b28582b082b5b28582b0b250b130) = box12271_9_gram19_run0 :=
  box12271_9_gram19_run0_eq

def box12271_9_gram19 : Tree 12 := .close 18 0x312021b932b892b682b5b28591b282b021b0b12082b5b28582b082b5b28582b0b250b130
private theorem box12271_9_gram19_checked : box12271_9_gram19.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box12271_9_gram19_run (by decide +kernel)

def box12271_9_gram17 : Tree 12 := .split 2 0x817387b3 0 11 (-7539852166901) box12271_9_gram18 box12271_9_gram19
private theorem box12271_9_gram17_checked : box12271_9_gram17.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box12271_9_gram17_run box12271_9_gram17_left_eq box12271_9_gram17_right_eq box12271_9_gram18_checked box12271_9_gram19_checked

private def box12271_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram16_right.bind (run row12271Orientation.signs 6 0x93b79785b183875353b8a3b7))).map Grid.toRows)
private def box12271_9_gram20_run0 : Option (Grid 12) := box12271_9_gram20_run0Rows.map Grid.ofRows
private theorem box12271_9_gram20_run0_eq : (box12271_9_gram16_right.bind (run row12271Orientation.signs 6 0x93b79785b183875353b8a3b7)) = box12271_9_gram20_run0 := by decide +kernel

private theorem box12271_9_gram20_run : box12271_9_gram16_right.bind (run row12271Orientation.signs 6 0x93b79785b183875353b8a3b7) = box12271_9_gram20_run0 :=
  box12271_9_gram20_run0_eq

private def box12271_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram20_run0 0 0 0 11 (-7539852166901) false).map Grid.toRows)
private def box12271_9_gram20_left : Option (Grid 12) := box12271_9_gram20_leftRows.map Grid.ofRows
private theorem box12271_9_gram20_left_eq : splitChild? row12271Orientation.signs box12271_9_gram20_run0 0 0 0 11 (-7539852166901) false = box12271_9_gram20_left := by decide +kernel

private def box12271_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram20_run0 0 0 0 11 (-7539852166901) true).map Grid.toRows)
private def box12271_9_gram20_right : Option (Grid 12) := box12271_9_gram20_rightRows.map Grid.ofRows
private theorem box12271_9_gram20_right_eq : splitChild? row12271Orientation.signs box12271_9_gram20_run0 0 0 0 11 (-7539852166901) true = box12271_9_gram20_right := by decide +kernel

private def box12271_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram20_left.bind (run row12271Orientation.signs 20 0xb63232b06370b230321032b860b782b5b285705360b250b282b0213032b870b882b5b28582b0b250))).map Grid.toRows)
private def box12271_9_gram21_run0 : Option (Grid 12) := box12271_9_gram21_run0Rows.map Grid.ofRows
private theorem box12271_9_gram21_run0_eq : (box12271_9_gram20_left.bind (run row12271Orientation.signs 20 0xb63232b06370b230321032b860b782b5b285705360b250b282b0213032b870b882b5b28582b0b250)) = box12271_9_gram21_run0 := by decide +kernel

private theorem box12271_9_gram21_run : box12271_9_gram20_left.bind (run row12271Orientation.signs 20 0xb63232b06370b230321032b860b782b5b285705360b250b282b0213032b870b882b5b28582b0b250) = box12271_9_gram21_run0 :=
  box12271_9_gram21_run0_eq

def box12271_9_gram21 : Tree 12 := .close 20 0xb63232b06370b230321032b860b782b5b285705360b250b282b0213032b870b882b5b28582b0b250
private theorem box12271_9_gram21_checked : box12271_9_gram21.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram20_left = true :=
  Tree.checkToFrom_close_eq box12271_9_gram21_run (by decide +kernel)

private def box12271_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram20_right.bind (run row12271Orientation.signs 32 0x61b7b1a7a194a983a183815393b291b281b261b2513292b182b032b0b130613021306320b120321032b892b682b5b28560b282b021305120321032b882b5b28582b021b0b250b130))).map Grid.toRows)
private def box12271_9_gram22_run0 : Option (Grid 12) := box12271_9_gram22_run0Rows.map Grid.ofRows
private theorem box12271_9_gram22_run0_eq : (box12271_9_gram20_right.bind (run row12271Orientation.signs 32 0x61b7b1a7a194a983a183815393b291b281b261b2513292b182b032b0b130613021306320b120321032b892b682b5b28560b282b021305120321032b882b5b28582b021b0b250b130)) = box12271_9_gram22_run0 := by decide +kernel

private def box12271_9_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram22_run0.bind (run row12271Orientation.signs 4 0x61b7b1a7a194a983))).map Grid.toRows)
private def box12271_9_gram22_run32 : Option (Grid 12) := box12271_9_gram22_run32Rows.map Grid.ofRows
private theorem box12271_9_gram22_run32_eq : (box12271_9_gram22_run0.bind (run row12271Orientation.signs 4 0x61b7b1a7a194a983)) = box12271_9_gram22_run32 := by decide +kernel

private theorem box12271_9_gram22_run : box12271_9_gram20_right.bind (run row12271Orientation.signs 36 0x61b7b1a7a194a983a183815393b291b281b261b2513292b182b032b0b130613021306320b120321032b892b682b5b28560b282b021305120321032b882b5b28582b021b0b250b130) = box12271_9_gram22_run32 :=
  run_from_eq row12271Orientation.signs 32 4 0x61b7b1a7a194a983a183815393b291b281b261b2513292b182b032b0b130613021306320b120321032b892b682b5b28560b282b021305120321032b882b5b28582b021b0b250b130 box12271_9_gram22_run0_eq (box12271_9_gram22_run32_eq)

def box12271_9_gram22 : Tree 12 := .close 36 0x61b7b1a7a194a983a183815393b291b281b261b2513292b182b032b0b130613021306320b120321032b892b682b5b28560b282b021305120321032b882b5b28582b021b0b250b130
private theorem box12271_9_gram22_checked : box12271_9_gram22.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram20_right = true :=
  Tree.checkToFrom_close_eq box12271_9_gram22_run (by decide +kernel)

def box12271_9_gram20 : Tree 12 := .split 6 0x93b79785b183875353b8a3b7 0 11 (-7539852166901) box12271_9_gram21 box12271_9_gram22
private theorem box12271_9_gram20_checked : box12271_9_gram20.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram16_right = true :=
  Tree.checkToFrom_split_eq box12271_9_gram20_run box12271_9_gram20_left_eq box12271_9_gram20_right_eq box12271_9_gram21_checked box12271_9_gram22_checked

def box12271_9_gram16 : Tree 12 := .split 4 0x82b5b25050b250b8 3 11 (-168742723994950) box12271_9_gram17 box12271_9_gram20
private theorem box12271_9_gram16_checked : box12271_9_gram16.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box12271_9_gram16_run box12271_9_gram16_left_eq box12271_9_gram16_right_eq box12271_9_gram17_checked box12271_9_gram20_checked

def box12271_9_gram10 : Tree 12 := .split 1 0x8753 0 11 (-31431195986317) box12271_9_gram11 box12271_9_gram16
private theorem box12271_9_gram10_checked : box12271_9_gram10.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram9_left = true :=
  Tree.checkToFrom_split_eq box12271_9_gram10_run box12271_9_gram10_left_eq box12271_9_gram10_right_eq box12271_9_gram11_checked box12271_9_gram16_checked

private def box12271_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram9_right.bind (run row12271Orientation.signs 9 0x605265b360b36073507363b870b863b787b3))).map Grid.toRows)
private def box12271_9_gram23_run0 : Option (Grid 12) := box12271_9_gram23_run0Rows.map Grid.ofRows
private theorem box12271_9_gram23_run0_eq : (box12271_9_gram9_right.bind (run row12271Orientation.signs 9 0x605265b360b36073507363b870b863b787b3)) = box12271_9_gram23_run0 := by decide +kernel

private theorem box12271_9_gram23_run : box12271_9_gram9_right.bind (run row12271Orientation.signs 9 0x605265b360b36073507363b870b863b787b3) = box12271_9_gram23_run0 :=
  box12271_9_gram23_run0_eq

private def box12271_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram23_run0 0 0 0 11 (-31431195986317) false).map Grid.toRows)
private def box12271_9_gram23_left : Option (Grid 12) := box12271_9_gram23_leftRows.map Grid.ofRows
private theorem box12271_9_gram23_left_eq : splitChild? row12271Orientation.signs box12271_9_gram23_run0 0 0 0 11 (-31431195986317) false = box12271_9_gram23_left := by decide +kernel

private def box12271_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_9_gram23_run0 0 0 0 11 (-31431195986317) true).map Grid.toRows)
private def box12271_9_gram23_right : Option (Grid 12) := box12271_9_gram23_rightRows.map Grid.ofRows
private theorem box12271_9_gram23_right_eq : splitChild? row12271Orientation.signs box12271_9_gram23_run0 0 0 0 11 (-31431195986317) true = box12271_9_gram23_right := by decide +kernel

private def box12271_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram23_left.bind (run row12271Orientation.signs 1 0xb630))).map Grid.toRows)
private def box12271_9_gram24_run0 : Option (Grid 12) := box12271_9_gram24_run0Rows.map Grid.ofRows
private theorem box12271_9_gram24_run0_eq : (box12271_9_gram23_left.bind (run row12271Orientation.signs 1 0xb630)) = box12271_9_gram24_run0 := by decide +kernel

private theorem box12271_9_gram24_run : box12271_9_gram23_left.bind (run row12271Orientation.signs 1 0xb630) = box12271_9_gram24_run0 :=
  box12271_9_gram24_run0_eq

def box12271_9_gram24 : Tree 12 := .close 1 0xb630
private theorem box12271_9_gram24_checked : box12271_9_gram24.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram23_left = true :=
  Tree.checkToFrom_close_eq box12271_9_gram24_run (by decide +kernel)

private def box12271_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_9_gram23_right.bind (run row12271Orientation.signs 5 0x605250b865b360b363b0))).map Grid.toRows)
private def box12271_9_gram25_run0 : Option (Grid 12) := box12271_9_gram25_run0Rows.map Grid.ofRows
private theorem box12271_9_gram25_run0_eq : (box12271_9_gram23_right.bind (run row12271Orientation.signs 5 0x605250b865b360b363b0)) = box12271_9_gram25_run0 := by decide +kernel

private theorem box12271_9_gram25_run : box12271_9_gram23_right.bind (run row12271Orientation.signs 5 0x605250b865b360b363b0) = box12271_9_gram25_run0 :=
  box12271_9_gram25_run0_eq

def box12271_9_gram25 : Tree 12 := .close 5 0x605250b865b360b363b0
private theorem box12271_9_gram25_checked : box12271_9_gram25.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram23_right = true :=
  Tree.checkToFrom_close_eq box12271_9_gram25_run (by decide +kernel)

def box12271_9_gram23 : Tree 12 := .split 9 0x605265b360b36073507363b870b863b787b3 0 11 (-31431195986317) box12271_9_gram24 box12271_9_gram25
private theorem box12271_9_gram23_checked : box12271_9_gram23.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram9_right = true :=
  Tree.checkToFrom_split_eq box12271_9_gram23_run box12271_9_gram23_left_eq box12271_9_gram23_right_eq box12271_9_gram24_checked box12271_9_gram25_checked

def box12271_9_gram9 : Tree 12 := .split 0 0x0 3 11 (-130003205782059) box12271_9_gram10 box12271_9_gram23
private theorem box12271_9_gram9_checked : box12271_9_gram9.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box12271_9_gram9_run box12271_9_gram9_left_eq box12271_9_gram9_right_eq box12271_9_gram10_checked box12271_9_gram23_checked

def box12271_9_gram1 : Tree 12 := .split 0 0x0 0 11 (-79213883625148) box12271_9_gram2 box12271_9_gram9
theorem box12271_9_gram1_checked : box12271_9_gram1.checkToFrom row12271Orientation.signs (fun _ => false) box12271_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box12271_9_gram1_run box12271_9_gram1_left_eq box12271_9_gram1_right_eq box12271_9_gram2_checked box12271_9_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
