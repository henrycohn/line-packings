module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box11.Bounds

/-! # Gram checks for row 12271 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12271_11_gram1_run : box12271_11_gram0_left.bind (run row12271Orientation.signs 0 0x0) = box12271_11_gram0_left :=
  run_from_zero row12271Orientation.signs 0 box12271_11_gram0_left

private def box12271_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram0_left 0 0 0 11 (-77087116748023) false).map Grid.toRows)
private def box12271_11_gram1_left : Option (Grid 12) := box12271_11_gram1_leftRows.map Grid.ofRows
private theorem box12271_11_gram1_left_eq : splitChild? row12271Orientation.signs box12271_11_gram0_left 0 0 0 11 (-77087116748023) false = box12271_11_gram1_left := by decide +kernel

private def box12271_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram0_left 0 0 0 11 (-77087116748023) true).map Grid.toRows)
private def box12271_11_gram1_right : Option (Grid 12) := box12271_11_gram1_rightRows.map Grid.ofRows
private theorem box12271_11_gram1_right_eq : splitChild? row12271Orientation.signs box12271_11_gram0_left 0 0 0 11 (-77087116748023) true = box12271_11_gram1_right := by decide +kernel

private theorem box12271_11_gram2_run : box12271_11_gram1_left.bind (run row12271Orientation.signs 0 0x0) = box12271_11_gram1_left :=
  run_from_zero row12271Orientation.signs 0 box12271_11_gram1_left

private def box12271_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram1_left 0 0 3 11 (-140886843501691) false).map Grid.toRows)
private def box12271_11_gram2_left : Option (Grid 12) := box12271_11_gram2_leftRows.map Grid.ofRows
private theorem box12271_11_gram2_left_eq : splitChild? row12271Orientation.signs box12271_11_gram1_left 0 0 3 11 (-140886843501691) false = box12271_11_gram2_left := by decide +kernel

private def box12271_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram1_left 0 0 3 11 (-140886843501691) true).map Grid.toRows)
private def box12271_11_gram2_right : Option (Grid 12) := box12271_11_gram2_rightRows.map Grid.ofRows
private theorem box12271_11_gram2_right_eq : splitChild? row12271Orientation.signs box12271_11_gram1_left 0 0 3 11 (-140886843501691) true = box12271_11_gram2_right := by decide +kernel

private theorem box12271_11_gram3_run : box12271_11_gram2_left.bind (run row12271Orientation.signs 0 0x0) = box12271_11_gram2_left :=
  run_from_zero row12271Orientation.signs 0 box12271_11_gram2_left

private def box12271_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram2_left 0 0 0 11 (-124638488542978) false).map Grid.toRows)
private def box12271_11_gram3_left : Option (Grid 12) := box12271_11_gram3_leftRows.map Grid.ofRows
private theorem box12271_11_gram3_left_eq : splitChild? row12271Orientation.signs box12271_11_gram2_left 0 0 0 11 (-124638488542978) false = box12271_11_gram3_left := by decide +kernel

private def box12271_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram2_left 0 0 0 11 (-124638488542978) true).map Grid.toRows)
private def box12271_11_gram3_right : Option (Grid 12) := box12271_11_gram3_rightRows.map Grid.ofRows
private theorem box12271_11_gram3_right_eq : splitChild? row12271Orientation.signs box12271_11_gram2_left 0 0 0 11 (-124638488542978) true = box12271_11_gram3_right := by decide +kernel

private def box12271_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram3_left.bind (run row12271Orientation.signs 9 0xb07370b272b121b0b130b210b07370b2b130))).map Grid.toRows)
private def box12271_11_gram4_run0 : Option (Grid 12) := box12271_11_gram4_run0Rows.map Grid.ofRows
private theorem box12271_11_gram4_run0_eq : (box12271_11_gram3_left.bind (run row12271Orientation.signs 9 0xb07370b272b121b0b130b210b07370b2b130)) = box12271_11_gram4_run0 := by decide +kernel

private theorem box12271_11_gram4_run : box12271_11_gram3_left.bind (run row12271Orientation.signs 9 0xb07370b272b121b0b130b210b07370b2b130) = box12271_11_gram4_run0 :=
  box12271_11_gram4_run0_eq

def box12271_11_gram4 : Tree 12 := .close 9 0xb07370b272b121b0b130b210b07370b2b130
private theorem box12271_11_gram4_checked : box12271_11_gram4.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box12271_11_gram4_run (by decide +kernel)

private theorem box12271_11_gram5_run : box12271_11_gram3_right.bind (run row12271Orientation.signs 0 0x0) = box12271_11_gram3_right :=
  run_from_zero row12271Orientation.signs 0 box12271_11_gram3_right

private def box12271_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram3_right 0 0 3 11 (-174553978761699) false).map Grid.toRows)
private def box12271_11_gram5_left : Option (Grid 12) := box12271_11_gram5_leftRows.map Grid.ofRows
private theorem box12271_11_gram5_left_eq : splitChild? row12271Orientation.signs box12271_11_gram3_right 0 0 3 11 (-174553978761699) false = box12271_11_gram5_left := by decide +kernel

private def box12271_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram3_right 0 0 3 11 (-174553978761699) true).map Grid.toRows)
private def box12271_11_gram5_right : Option (Grid 12) := box12271_11_gram5_rightRows.map Grid.ofRows
private theorem box12271_11_gram5_right_eq : splitChild? row12271Orientation.signs box12271_11_gram3_right 0 0 3 11 (-174553978761699) true = box12271_11_gram5_right := by decide +kernel

private def box12271_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram5_left.bind (run row12271Orientation.signs 7 0xb052507370b87083875353b887b3))).map Grid.toRows)
private def box12271_11_gram6_run0 : Option (Grid 12) := box12271_11_gram6_run0Rows.map Grid.ofRows
private theorem box12271_11_gram6_run0_eq : (box12271_11_gram5_left.bind (run row12271Orientation.signs 7 0xb052507370b87083875353b887b3)) = box12271_11_gram6_run0 := by decide +kernel

private theorem box12271_11_gram6_run : box12271_11_gram5_left.bind (run row12271Orientation.signs 7 0xb052507370b87083875353b887b3) = box12271_11_gram6_run0 :=
  box12271_11_gram6_run0_eq

def box12271_11_gram6 : Tree 12 := .close 7 0xb052507370b87083875353b887b3
private theorem box12271_11_gram6_checked : box12271_11_gram6.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box12271_11_gram6_run (by decide +kernel)

private def box12271_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram5_right.bind (run row12271Orientation.signs 4 0xb07370b8708387b3))).map Grid.toRows)
private def box12271_11_gram7_run0 : Option (Grid 12) := box12271_11_gram7_run0Rows.map Grid.ofRows
private theorem box12271_11_gram7_run0_eq : (box12271_11_gram5_right.bind (run row12271Orientation.signs 4 0xb07370b8708387b3)) = box12271_11_gram7_run0 := by decide +kernel

private theorem box12271_11_gram7_run : box12271_11_gram5_right.bind (run row12271Orientation.signs 4 0xb07370b8708387b3) = box12271_11_gram7_run0 :=
  box12271_11_gram7_run0_eq

def box12271_11_gram7 : Tree 12 := .close 4 0xb07370b8708387b3
private theorem box12271_11_gram7_checked : box12271_11_gram7.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box12271_11_gram7_run (by decide +kernel)

def box12271_11_gram5 : Tree 12 := .split 0 0x0 3 11 (-174553978761699) box12271_11_gram6 box12271_11_gram7
private theorem box12271_11_gram5_checked : box12271_11_gram5.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box12271_11_gram5_run box12271_11_gram5_left_eq box12271_11_gram5_right_eq box12271_11_gram6_checked box12271_11_gram7_checked

def box12271_11_gram3 : Tree 12 := .split 0 0x0 0 11 (-124638488542978) box12271_11_gram4 box12271_11_gram5
private theorem box12271_11_gram3_checked : box12271_11_gram3.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box12271_11_gram3_run box12271_11_gram3_left_eq box12271_11_gram3_right_eq box12271_11_gram4_checked box12271_11_gram5_checked

private def box12271_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram2_right.bind (run row12271Orientation.signs 15 0xb0737062b36060b37253b320321053b821b0b380b13063b863b7b083b173))).map Grid.toRows)
private def box12271_11_gram8_run0 : Option (Grid 12) := box12271_11_gram8_run0Rows.map Grid.ofRows
private theorem box12271_11_gram8_run0_eq : (box12271_11_gram2_right.bind (run row12271Orientation.signs 15 0xb0737062b36060b37253b320321053b821b0b380b13063b863b7b083b173)) = box12271_11_gram8_run0 := by decide +kernel

private theorem box12271_11_gram8_run : box12271_11_gram2_right.bind (run row12271Orientation.signs 15 0xb0737062b36060b37253b320321053b821b0b380b13063b863b7b083b173) = box12271_11_gram8_run0 :=
  box12271_11_gram8_run0_eq

def box12271_11_gram8 : Tree 12 := .close 15 0xb0737062b36060b37253b320321053b821b0b380b13063b863b7b083b173
private theorem box12271_11_gram8_checked : box12271_11_gram8.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram2_right = true :=
  Tree.checkToFrom_close_eq box12271_11_gram8_run (by decide +kernel)

def box12271_11_gram2 : Tree 12 := .split 0 0x0 3 11 (-140886843501691) box12271_11_gram3 box12271_11_gram8
private theorem box12271_11_gram2_checked : box12271_11_gram2.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box12271_11_gram2_run box12271_11_gram2_left_eq box12271_11_gram2_right_eq box12271_11_gram3_checked box12271_11_gram8_checked

private theorem box12271_11_gram9_run : box12271_11_gram1_right.bind (run row12271Orientation.signs 0 0x0) = box12271_11_gram1_right :=
  run_from_zero row12271Orientation.signs 0 box12271_11_gram1_right

private def box12271_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram1_right 0 0 3 11 (-131280148111517) false).map Grid.toRows)
private def box12271_11_gram9_left : Option (Grid 12) := box12271_11_gram9_leftRows.map Grid.ofRows
private theorem box12271_11_gram9_left_eq : splitChild? row12271Orientation.signs box12271_11_gram1_right 0 0 3 11 (-131280148111517) false = box12271_11_gram9_left := by decide +kernel

private def box12271_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram1_right 0 0 3 11 (-131280148111517) true).map Grid.toRows)
private def box12271_11_gram9_right : Option (Grid 12) := box12271_11_gram9_rightRows.map Grid.ofRows
private theorem box12271_11_gram9_right_eq : splitChild? row12271Orientation.signs box12271_11_gram1_right 0 0 3 11 (-131280148111517) true = box12271_11_gram9_right := by decide +kernel

private def box12271_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram9_left.bind (run row12271Orientation.signs 1 0x8753))).map Grid.toRows)
private def box12271_11_gram10_run0 : Option (Grid 12) := box12271_11_gram10_run0Rows.map Grid.ofRows
private theorem box12271_11_gram10_run0_eq : (box12271_11_gram9_left.bind (run row12271Orientation.signs 1 0x8753)) = box12271_11_gram10_run0 := by decide +kernel

private theorem box12271_11_gram10_run : box12271_11_gram9_left.bind (run row12271Orientation.signs 1 0x8753) = box12271_11_gram10_run0 :=
  box12271_11_gram10_run0_eq

private def box12271_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram10_run0 0 0 0 11 (-29535744953068) false).map Grid.toRows)
private def box12271_11_gram10_left : Option (Grid 12) := box12271_11_gram10_leftRows.map Grid.ofRows
private theorem box12271_11_gram10_left_eq : splitChild? row12271Orientation.signs box12271_11_gram10_run0 0 0 0 11 (-29535744953068) false = box12271_11_gram10_left := by decide +kernel

private def box12271_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram10_run0 0 0 0 11 (-29535744953068) true).map Grid.toRows)
private def box12271_11_gram10_right : Option (Grid 12) := box12271_11_gram10_rightRows.map Grid.ofRows
private theorem box12271_11_gram10_right_eq : splitChild? row12271Orientation.signs box12271_11_gram10_run0 0 0 0 11 (-29535744953068) true = box12271_11_gram10_right := by decide +kernel

private def box12271_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram10_left.bind (run row12271Orientation.signs 2 0x70b850b2))).map Grid.toRows)
private def box12271_11_gram11_run0 : Option (Grid 12) := box12271_11_gram11_run0Rows.map Grid.ofRows
private theorem box12271_11_gram11_run0_eq : (box12271_11_gram10_left.bind (run row12271Orientation.signs 2 0x70b850b2)) = box12271_11_gram11_run0 := by decide +kernel

private theorem box12271_11_gram11_run : box12271_11_gram10_left.bind (run row12271Orientation.signs 2 0x70b850b2) = box12271_11_gram11_run0 :=
  box12271_11_gram11_run0_eq

private def box12271_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram11_run0 0 0 3 11 (-169750631066612) false).map Grid.toRows)
private def box12271_11_gram11_left : Option (Grid 12) := box12271_11_gram11_leftRows.map Grid.ofRows
private theorem box12271_11_gram11_left_eq : splitChild? row12271Orientation.signs box12271_11_gram11_run0 0 0 3 11 (-169750631066612) false = box12271_11_gram11_left := by decide +kernel

private def box12271_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram11_run0 0 0 3 11 (-169750631066612) true).map Grid.toRows)
private def box12271_11_gram11_right : Option (Grid 12) := box12271_11_gram11_rightRows.map Grid.ofRows
private theorem box12271_11_gram11_right_eq : splitChild? row12271Orientation.signs box12271_11_gram11_run0 0 0 3 11 (-169750631066612) true = box12271_11_gram11_right := by decide +kernel

private def box12271_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram11_left.bind (run row12271Orientation.signs 9 0x5073a04170b8b1838173875353b8a3b787b3))).map Grid.toRows)
private def box12271_11_gram12_run0 : Option (Grid 12) := box12271_11_gram12_run0Rows.map Grid.ofRows
private theorem box12271_11_gram12_run0_eq : (box12271_11_gram11_left.bind (run row12271Orientation.signs 9 0x5073a04170b8b1838173875353b8a3b787b3)) = box12271_11_gram12_run0 := by decide +kernel

private theorem box12271_11_gram12_run : box12271_11_gram11_left.bind (run row12271Orientation.signs 9 0x5073a04170b8b1838173875353b8a3b787b3) = box12271_11_gram12_run0 :=
  box12271_11_gram12_run0_eq

private def box12271_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram12_run0 0 0 0 11 (-53311430850546) false).map Grid.toRows)
private def box12271_11_gram12_left : Option (Grid 12) := box12271_11_gram12_leftRows.map Grid.ofRows
private theorem box12271_11_gram12_left_eq : splitChild? row12271Orientation.signs box12271_11_gram12_run0 0 0 0 11 (-53311430850546) false = box12271_11_gram12_left := by decide +kernel

private def box12271_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram12_run0 0 0 0 11 (-53311430850546) true).map Grid.toRows)
private def box12271_11_gram12_right : Option (Grid 12) := box12271_11_gram12_rightRows.map Grid.ofRows
private theorem box12271_11_gram12_right_eq : splitChild? row12271Orientation.signs box12271_11_gram12_run0 0 0 0 11 (-53311430850546) true = box12271_11_gram12_right := by decide +kernel

private def box12271_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram12_left.bind (run row12271Orientation.signs 25 0xb28082b5b28580a3a073705350b282b0b25082b580a3a073705350b2b25050b2b052b250a08770b3507350b270b1b250b130))).map Grid.toRows)
private def box12271_11_gram13_run0 : Option (Grid 12) := box12271_11_gram13_run0Rows.map Grid.ofRows
private theorem box12271_11_gram13_run0_eq : (box12271_11_gram12_left.bind (run row12271Orientation.signs 25 0xb28082b5b28580a3a073705350b282b0b25082b580a3a073705350b2b25050b2b052b250a08770b3507350b270b1b250b130)) = box12271_11_gram13_run0 := by decide +kernel

private theorem box12271_11_gram13_run : box12271_11_gram12_left.bind (run row12271Orientation.signs 25 0xb28082b5b28580a3a073705350b282b0b25082b580a3a073705350b2b25050b2b052b250a08770b3507350b270b1b250b130) = box12271_11_gram13_run0 :=
  box12271_11_gram13_run0_eq

def box12271_11_gram13 : Tree 12 := .close 25 0xb28082b5b28580a3a073705350b282b0b25082b580a3a073705350b2b25050b2b052b250a08770b3507350b270b1b250b130
private theorem box12271_11_gram13_checked : box12271_11_gram13.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box12271_11_gram13_run (by decide +kernel)

private def box12271_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram12_right.bind (run row12271Orientation.signs 30 0x321021b932b892b682b5b28591b2b982b13292b182b02130321032b892b682b5b28582b02130321032b882b5b28582b0b25050b882b550b2b250b130))).map Grid.toRows)
private def box12271_11_gram14_run0 : Option (Grid 12) := box12271_11_gram14_run0Rows.map Grid.ofRows
private theorem box12271_11_gram14_run0_eq : (box12271_11_gram12_right.bind (run row12271Orientation.signs 30 0x321021b932b892b682b5b28591b2b982b13292b182b02130321032b892b682b5b28582b02130321032b882b5b28582b0b25050b882b550b2b250b130)) = box12271_11_gram14_run0 := by decide +kernel

private theorem box12271_11_gram14_run : box12271_11_gram12_right.bind (run row12271Orientation.signs 30 0x321021b932b892b682b5b28591b2b982b13292b182b02130321032b892b682b5b28582b02130321032b882b5b28582b0b25050b882b550b2b250b130) = box12271_11_gram14_run0 :=
  box12271_11_gram14_run0_eq

def box12271_11_gram14 : Tree 12 := .close 30 0x321021b932b892b682b5b28591b2b982b13292b182b02130321032b892b682b5b28582b02130321032b882b5b28582b0b25050b882b550b2b250b130
private theorem box12271_11_gram14_checked : box12271_11_gram14.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box12271_11_gram14_run (by decide +kernel)

def box12271_11_gram12 : Tree 12 := .split 9 0x5073a04170b8b1838173875353b8a3b787b3 0 11 (-53311430850546) box12271_11_gram13 box12271_11_gram14
private theorem box12271_11_gram12_checked : box12271_11_gram12.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram11_left = true :=
  Tree.checkToFrom_split_eq box12271_11_gram12_run box12271_11_gram12_left_eq box12271_11_gram12_right_eq box12271_11_gram13_checked box12271_11_gram14_checked

private def box12271_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram11_right.bind (run row12271Orientation.signs 32 0x321032b882b521b5b28582b0b250b13051302130321032b850b882b5b2858073705350b2b05282b051b021b0b250b130b0735073875350b2b25053b870b850b887b3b183b073))).map Grid.toRows)
private def box12271_11_gram15_run0 : Option (Grid 12) := box12271_11_gram15_run0Rows.map Grid.ofRows
private theorem box12271_11_gram15_run0_eq : (box12271_11_gram11_right.bind (run row12271Orientation.signs 32 0x321032b882b521b5b28582b0b250b13051302130321032b850b882b5b2858073705350b2b05282b051b021b0b250b130b0735073875350b2b25053b870b850b887b3b183b073)) = box12271_11_gram15_run0 := by decide +kernel

private def box12271_11_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram15_run0.bind (run row12271Orientation.signs 3 0x321032b882b5))).map Grid.toRows)
private def box12271_11_gram15_run32 : Option (Grid 12) := box12271_11_gram15_run32Rows.map Grid.ofRows
private theorem box12271_11_gram15_run32_eq : (box12271_11_gram15_run0.bind (run row12271Orientation.signs 3 0x321032b882b5)) = box12271_11_gram15_run32 := by decide +kernel

private theorem box12271_11_gram15_run : box12271_11_gram11_right.bind (run row12271Orientation.signs 35 0x321032b882b521b5b28582b0b250b13051302130321032b850b882b5b2858073705350b2b05282b051b021b0b250b130b0735073875350b2b25053b870b850b887b3b183b073) = box12271_11_gram15_run32 :=
  run_from_eq row12271Orientation.signs 32 3 0x321032b882b521b5b28582b0b250b13051302130321032b850b882b5b2858073705350b2b05282b051b021b0b250b130b0735073875350b2b25053b870b850b887b3b183b073 box12271_11_gram15_run0_eq (box12271_11_gram15_run32_eq)

def box12271_11_gram15 : Tree 12 := .close 35 0x321032b882b521b5b28582b0b250b13051302130321032b850b882b5b2858073705350b2b05282b051b021b0b250b130b0735073875350b2b25053b870b850b887b3b183b073
private theorem box12271_11_gram15_checked : box12271_11_gram15.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box12271_11_gram15_run (by decide +kernel)

def box12271_11_gram11 : Tree 12 := .split 2 0x70b850b2 3 11 (-169750631066612) box12271_11_gram12 box12271_11_gram15
private theorem box12271_11_gram11_checked : box12271_11_gram11.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram10_left = true :=
  Tree.checkToFrom_split_eq box12271_11_gram11_run box12271_11_gram11_left_eq box12271_11_gram11_right_eq box12271_11_gram12_checked box12271_11_gram15_checked

private def box12271_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram10_right.bind (run row12271Orientation.signs 4 0x82b5b25050b250b8))).map Grid.toRows)
private def box12271_11_gram16_run0 : Option (Grid 12) := box12271_11_gram16_run0Rows.map Grid.ofRows
private theorem box12271_11_gram16_run0_eq : (box12271_11_gram10_right.bind (run row12271Orientation.signs 4 0x82b5b25050b250b8)) = box12271_11_gram16_run0 := by decide +kernel

private theorem box12271_11_gram16_run : box12271_11_gram10_right.bind (run row12271Orientation.signs 4 0x82b5b25050b250b8) = box12271_11_gram16_run0 :=
  box12271_11_gram16_run0_eq

private def box12271_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram16_run0 0 0 3 11 (-169750631066612) false).map Grid.toRows)
private def box12271_11_gram16_left : Option (Grid 12) := box12271_11_gram16_leftRows.map Grid.ofRows
private theorem box12271_11_gram16_left_eq : splitChild? row12271Orientation.signs box12271_11_gram16_run0 0 0 3 11 (-169750631066612) false = box12271_11_gram16_left := by decide +kernel

private def box12271_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram16_run0 0 0 3 11 (-169750631066612) true).map Grid.toRows)
private def box12271_11_gram16_right : Option (Grid 12) := box12271_11_gram16_rightRows.map Grid.ofRows
private theorem box12271_11_gram16_right_eq : splitChild? row12271Orientation.signs box12271_11_gram16_run0 0 0 3 11 (-169750631066612) true = box12271_11_gram16_right := by decide +kernel

private def box12271_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram16_left.bind (run row12271Orientation.signs 4 0xa0838173a3b787b3))).map Grid.toRows)
private def box12271_11_gram17_run0 : Option (Grid 12) := box12271_11_gram17_run0Rows.map Grid.ofRows
private theorem box12271_11_gram17_run0_eq : (box12271_11_gram16_left.bind (run row12271Orientation.signs 4 0xa0838173a3b787b3)) = box12271_11_gram17_run0 := by decide +kernel

private theorem box12271_11_gram17_run : box12271_11_gram16_left.bind (run row12271Orientation.signs 4 0xa0838173a3b787b3) = box12271_11_gram17_run0 :=
  box12271_11_gram17_run0_eq

private def box12271_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram17_run0 0 0 0 11 (-5760059055591) false).map Grid.toRows)
private def box12271_11_gram17_left : Option (Grid 12) := box12271_11_gram17_leftRows.map Grid.ofRows
private theorem box12271_11_gram17_left_eq : splitChild? row12271Orientation.signs box12271_11_gram17_run0 0 0 0 11 (-5760059055591) false = box12271_11_gram17_left := by decide +kernel

private def box12271_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram17_run0 0 0 0 11 (-5760059055591) true).map Grid.toRows)
private def box12271_11_gram17_right : Option (Grid 12) := box12271_11_gram17_rightRows.map Grid.ofRows
private theorem box12271_11_gram17_right_eq : splitChild? row12271Orientation.signs box12271_11_gram17_run0 0 0 0 11 (-5760059055591) true = box12271_11_gram17_right := by decide +kernel

private def box12271_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram17_left.bind (run row12271Orientation.signs 32 0xb9212130b120321021b932b892b682b5b285b1a4a18391b281b292b182b02130b120321032b892b682b5b28582b021b082b5b285b18382b0b25050b882b5b28550b282b0b250b130))).map Grid.toRows)
private def box12271_11_gram18_run0 : Option (Grid 12) := box12271_11_gram18_run0Rows.map Grid.ofRows
private theorem box12271_11_gram18_run0_eq : (box12271_11_gram17_left.bind (run row12271Orientation.signs 32 0xb9212130b120321021b932b892b682b5b285b1a4a18391b281b292b182b02130b120321032b892b682b5b28582b021b082b5b285b18382b0b25050b882b5b28550b282b0b250b130)) = box12271_11_gram18_run0 := by decide +kernel

private def box12271_11_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram18_run0.bind (run row12271Orientation.signs 4 0xb9212130b1203210))).map Grid.toRows)
private def box12271_11_gram18_run32 : Option (Grid 12) := box12271_11_gram18_run32Rows.map Grid.ofRows
private theorem box12271_11_gram18_run32_eq : (box12271_11_gram18_run0.bind (run row12271Orientation.signs 4 0xb9212130b1203210)) = box12271_11_gram18_run32 := by decide +kernel

private theorem box12271_11_gram18_run : box12271_11_gram17_left.bind (run row12271Orientation.signs 36 0xb9212130b120321021b932b892b682b5b285b1a4a18391b281b292b182b02130b120321032b892b682b5b28582b021b082b5b285b18382b0b25050b882b5b28550b282b0b250b130) = box12271_11_gram18_run32 :=
  run_from_eq row12271Orientation.signs 32 4 0xb9212130b120321021b932b892b682b5b285b1a4a18391b281b292b182b02130b120321032b892b682b5b28582b021b082b5b285b18382b0b25050b882b5b28550b282b0b250b130 box12271_11_gram18_run0_eq (box12271_11_gram18_run32_eq)

def box12271_11_gram18 : Tree 12 := .close 36 0xb9212130b120321021b932b892b682b5b285b1a4a18391b281b292b182b02130b120321032b892b682b5b28582b021b082b5b285b18382b0b25050b882b5b28550b282b0b250b130
private theorem box12271_11_gram18_checked : box12271_11_gram18.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram17_left = true :=
  Tree.checkToFrom_close_eq box12271_11_gram18_run (by decide +kernel)

private def box12271_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram17_right.bind (run row12271Orientation.signs 28 0xa194a941a9b091b0b980a19490b290b1a9419031a18391b281b221b0b12092b682b5b28582b082b5b28582b082b5b285a0b382b0b250b130))).map Grid.toRows)
private def box12271_11_gram19_run0 : Option (Grid 12) := box12271_11_gram19_run0Rows.map Grid.ofRows
private theorem box12271_11_gram19_run0_eq : (box12271_11_gram17_right.bind (run row12271Orientation.signs 28 0xa194a941a9b091b0b980a19490b290b1a9419031a18391b281b221b0b12092b682b5b28582b082b5b28582b082b5b285a0b382b0b250b130)) = box12271_11_gram19_run0 := by decide +kernel

private theorem box12271_11_gram19_run : box12271_11_gram17_right.bind (run row12271Orientation.signs 28 0xa194a941a9b091b0b980a19490b290b1a9419031a18391b281b221b0b12092b682b5b28582b082b5b28582b082b5b285a0b382b0b250b130) = box12271_11_gram19_run0 :=
  box12271_11_gram19_run0_eq

def box12271_11_gram19 : Tree 12 := .close 28 0xa194a941a9b091b0b980a19490b290b1a9419031a18391b281b221b0b12092b682b5b28582b082b5b28582b082b5b285a0b382b0b250b130
private theorem box12271_11_gram19_checked : box12271_11_gram19.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram17_right = true :=
  Tree.checkToFrom_close_eq box12271_11_gram19_run (by decide +kernel)

def box12271_11_gram17 : Tree 12 := .split 4 0xa0838173a3b787b3 0 11 (-5760059055591) box12271_11_gram18 box12271_11_gram19
private theorem box12271_11_gram17_checked : box12271_11_gram17.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box12271_11_gram17_run box12271_11_gram17_left_eq box12271_11_gram17_right_eq box12271_11_gram18_checked box12271_11_gram19_checked

private def box12271_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram16_right.bind (run row12271Orientation.signs 9 0x70b8b18365738173875353b8a3b763b787b3))).map Grid.toRows)
private def box12271_11_gram20_run0 : Option (Grid 12) := box12271_11_gram20_run0Rows.map Grid.ofRows
private theorem box12271_11_gram20_run0_eq : (box12271_11_gram16_right.bind (run row12271Orientation.signs 9 0x70b8b18365738173875353b8a3b763b787b3)) = box12271_11_gram20_run0 := by decide +kernel

private theorem box12271_11_gram20_run : box12271_11_gram16_right.bind (run row12271Orientation.signs 9 0x70b8b18365738173875353b8a3b763b787b3) = box12271_11_gram20_run0 :=
  box12271_11_gram20_run0_eq

private def box12271_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram20_run0 0 0 0 11 (-5760059055591) false).map Grid.toRows)
private def box12271_11_gram20_left : Option (Grid 12) := box12271_11_gram20_leftRows.map Grid.ofRows
private theorem box12271_11_gram20_left_eq : splitChild? row12271Orientation.signs box12271_11_gram20_run0 0 0 0 11 (-5760059055591) false = box12271_11_gram20_left := by decide +kernel

private def box12271_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram20_run0 0 0 0 11 (-5760059055591) true).map Grid.toRows)
private def box12271_11_gram20_right : Option (Grid 12) := box12271_11_gram20_rightRows.map Grid.ofRows
private theorem box12271_11_gram20_right_eq : splitChild? row12271Orientation.signs box12271_11_gram20_run0 0 0 0 11 (-5760059055591) true = box12271_11_gram20_right := by decide +kernel

private def box12271_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram20_left.bind (run row12271Orientation.signs 32 0xb620b61061b7b1a7b285a194a9836073705393b291b261b260b250b26152513282b032b051b02130321032b892b682b5b28570b382b0b250213032b870b850b8a1b782b5b28550b282b0b250b130))).map Grid.toRows)
private def box12271_11_gram21_run0 : Option (Grid 12) := box12271_11_gram21_run0Rows.map Grid.ofRows
private theorem box12271_11_gram21_run0_eq : (box12271_11_gram20_left.bind (run row12271Orientation.signs 32 0xb620b61061b7b1a7b285a194a9836073705393b291b261b260b250b26152513282b032b051b02130321032b892b682b5b28570b382b0b250213032b870b850b8a1b782b5b28550b282b0b250b130)) = box12271_11_gram21_run0 := by decide +kernel

private def box12271_11_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram21_run0.bind (run row12271Orientation.signs 7 0xb620b61061b7b1a7b285a194a983))).map Grid.toRows)
private def box12271_11_gram21_run32 : Option (Grid 12) := box12271_11_gram21_run32Rows.map Grid.ofRows
private theorem box12271_11_gram21_run32_eq : (box12271_11_gram21_run0.bind (run row12271Orientation.signs 7 0xb620b61061b7b1a7b285a194a983)) = box12271_11_gram21_run32 := by decide +kernel

private theorem box12271_11_gram21_run : box12271_11_gram20_left.bind (run row12271Orientation.signs 39 0xb620b61061b7b1a7b285a194a9836073705393b291b261b260b250b26152513282b032b051b02130321032b892b682b5b28570b382b0b250213032b870b850b8a1b782b5b28550b282b0b250b130) = box12271_11_gram21_run32 :=
  run_from_eq row12271Orientation.signs 32 7 0xb620b61061b7b1a7b285a194a9836073705393b291b261b260b250b26152513282b032b051b02130321032b892b682b5b28570b382b0b250213032b870b850b8a1b782b5b28550b282b0b250b130 box12271_11_gram21_run0_eq (box12271_11_gram21_run32_eq)

def box12271_11_gram21 : Tree 12 := .close 39 0xb620b61061b7b1a7b285a194a9836073705393b291b261b260b250b26152513282b032b051b02130321032b892b682b5b28570b382b0b250213032b870b850b8a1b782b5b28550b282b0b250b130
private theorem box12271_11_gram21_checked : box12271_11_gram21.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram20_left = true :=
  Tree.checkToFrom_close_eq box12271_11_gram21_run (by decide +kernel)

private def box12271_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram20_right.bind (run row12271Orientation.signs 32 0xa094a9b2a2b192b1a0b140b1b4a19031a2b0b190b980b196a276b176b28591a461a4a194a983a183a6738163a063725393b263b291b290b260b292b190b1903186b082b061b021306320321032b893b792b682b5b28593b291b260b2726197b082b061b0b130613021306320b120321032b892b690b682b5b28560b282b02130321032b882b5b28582b02130321032b890b882b5b285a0b382b021b0b250b130))).map Grid.toRows)
private def box12271_11_gram22_run0 : Option (Grid 12) := box12271_11_gram22_run0Rows.map Grid.ofRows
private theorem box12271_11_gram22_run0_eq : (box12271_11_gram20_right.bind (run row12271Orientation.signs 32 0xa094a9b2a2b192b1a0b140b1b4a19031a2b0b190b980b196a276b176b28591a461a4a194a983a183a6738163a063725393b263b291b290b260b292b190b1903186b082b061b021306320321032b893b792b682b5b28593b291b260b2726197b082b061b0b130613021306320b120321032b892b690b682b5b28560b282b02130321032b882b5b28582b02130321032b890b882b5b285a0b382b021b0b250b130)) = box12271_11_gram22_run0 := by decide +kernel

private def box12271_11_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram22_run0.bind (run row12271Orientation.signs 32 0xa094a9b2a2b192b1a0b140b1b4a19031a2b0b190b980b196a276b176b28591a461a4a194a983a183a6738163a063725393b263b291b290b260b292b190b1903186b082b061b021306320321032b893b792b682b5b28593b291b260b2726197b0))).map Grid.toRows)
private def box12271_11_gram22_run32 : Option (Grid 12) := box12271_11_gram22_run32Rows.map Grid.ofRows
private theorem box12271_11_gram22_run32_eq : (box12271_11_gram22_run0.bind (run row12271Orientation.signs 32 0xa094a9b2a2b192b1a0b140b1b4a19031a2b0b190b980b196a276b176b28591a461a4a194a983a183a6738163a063725393b263b291b290b260b292b190b1903186b082b061b021306320321032b893b792b682b5b28593b291b260b2726197b0)) = box12271_11_gram22_run32 := by decide +kernel

private def box12271_11_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram22_run32.bind (run row12271Orientation.signs 16 0xa094a9b2a2b192b1a0b140b1b4a19031a2b0b190b980b196a276b176b28591a4))).map Grid.toRows)
private def box12271_11_gram22_run64 : Option (Grid 12) := box12271_11_gram22_run64Rows.map Grid.ofRows
private theorem box12271_11_gram22_run64_eq : (box12271_11_gram22_run32.bind (run row12271Orientation.signs 16 0xa094a9b2a2b192b1a0b140b1b4a19031a2b0b190b980b196a276b176b28591a4)) = box12271_11_gram22_run64 := by decide +kernel

private theorem box12271_11_gram22_run : box12271_11_gram20_right.bind (run row12271Orientation.signs 80 0xa094a9b2a2b192b1a0b140b1b4a19031a2b0b190b980b196a276b176b28591a461a4a194a983a183a6738163a063725393b263b291b290b260b292b190b1903186b082b061b021306320321032b893b792b682b5b28593b291b260b2726197b082b061b0b130613021306320b120321032b892b690b682b5b28560b282b02130321032b882b5b28582b02130321032b890b882b5b285a0b382b021b0b250b130) = box12271_11_gram22_run64 :=
  run_from_eq row12271Orientation.signs 32 48 0xa094a9b2a2b192b1a0b140b1b4a19031a2b0b190b980b196a276b176b28591a461a4a194a983a183a6738163a063725393b263b291b290b260b292b190b1903186b082b061b021306320321032b893b792b682b5b28593b291b260b2726197b082b061b0b130613021306320b120321032b892b690b682b5b28560b282b02130321032b882b5b28582b02130321032b890b882b5b285a0b382b021b0b250b130 box12271_11_gram22_run0_eq (run_from_eq row12271Orientation.signs 32 16 0xa094a9b2a2b192b1a0b140b1b4a19031a2b0b190b980b196a276b176b28591a461a4a194a983a183a6738163a063725393b263b291b290b260b292b190b1903186b082b061b021306320321032b893b792b682b5b28593b291b260b2726197b0 box12271_11_gram22_run32_eq (box12271_11_gram22_run64_eq))

def box12271_11_gram22 : Tree 12 := .close 80 0xa094a9b2a2b192b1a0b140b1b4a19031a2b0b190b980b196a276b176b28591a461a4a194a983a183a6738163a063725393b263b291b290b260b292b190b1903186b082b061b021306320321032b893b792b682b5b28593b291b260b2726197b082b061b0b130613021306320b120321032b892b690b682b5b28560b282b02130321032b882b5b28582b02130321032b890b882b5b285a0b382b021b0b250b130
private theorem box12271_11_gram22_checked : box12271_11_gram22.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram20_right = true :=
  Tree.checkToFrom_close_eq box12271_11_gram22_run (by decide +kernel)

def box12271_11_gram20 : Tree 12 := .split 9 0x70b8b18365738173875353b8a3b763b787b3 0 11 (-5760059055591) box12271_11_gram21 box12271_11_gram22
private theorem box12271_11_gram20_checked : box12271_11_gram20.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box12271_11_gram20_run box12271_11_gram20_left_eq box12271_11_gram20_right_eq box12271_11_gram21_checked box12271_11_gram22_checked

def box12271_11_gram16 : Tree 12 := .split 4 0x82b5b25050b250b8 3 11 (-169750631066612) box12271_11_gram17 box12271_11_gram20
private theorem box12271_11_gram16_checked : box12271_11_gram16.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box12271_11_gram16_run box12271_11_gram16_left_eq box12271_11_gram16_right_eq box12271_11_gram17_checked box12271_11_gram20_checked

def box12271_11_gram10 : Tree 12 := .split 1 0x8753 0 11 (-29535744953068) box12271_11_gram11 box12271_11_gram16
private theorem box12271_11_gram10_checked : box12271_11_gram10.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram9_left = true :=
  Tree.checkToFrom_split_eq box12271_11_gram10_run box12271_11_gram10_left_eq box12271_11_gram10_right_eq box12271_11_gram11_checked box12271_11_gram16_checked

private def box12271_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram9_right.bind (run row12271Orientation.signs 8 0x60b353b8b386607363b870b863b787b3))).map Grid.toRows)
private def box12271_11_gram23_run0 : Option (Grid 12) := box12271_11_gram23_run0Rows.map Grid.ofRows
private theorem box12271_11_gram23_run0_eq : (box12271_11_gram9_right.bind (run row12271Orientation.signs 8 0x60b353b8b386607363b870b863b787b3)) = box12271_11_gram23_run0 := by decide +kernel

private theorem box12271_11_gram23_run : box12271_11_gram9_right.bind (run row12271Orientation.signs 8 0x60b353b8b386607363b870b863b787b3) = box12271_11_gram23_run0 :=
  box12271_11_gram23_run0_eq

private def box12271_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram23_run0 0 0 0 11 (-29535744953068) false).map Grid.toRows)
private def box12271_11_gram23_left : Option (Grid 12) := box12271_11_gram23_leftRows.map Grid.ofRows
private theorem box12271_11_gram23_left_eq : splitChild? row12271Orientation.signs box12271_11_gram23_run0 0 0 0 11 (-29535744953068) false = box12271_11_gram23_left := by decide +kernel

private def box12271_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_11_gram23_run0 0 0 0 11 (-29535744953068) true).map Grid.toRows)
private def box12271_11_gram23_right : Option (Grid 12) := box12271_11_gram23_rightRows.map Grid.ofRows
private theorem box12271_11_gram23_right_eq : splitChild? row12271Orientation.signs box12271_11_gram23_run0 0 0 0 11 (-29535744953068) true = box12271_11_gram23_right := by decide +kernel

private def box12271_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram23_left.bind (run row12271Orientation.signs 10 0x653263b0326053b8b37665b360b363b0b360b630))).map Grid.toRows)
private def box12271_11_gram24_run0 : Option (Grid 12) := box12271_11_gram24_run0Rows.map Grid.ofRows
private theorem box12271_11_gram24_run0_eq : (box12271_11_gram23_left.bind (run row12271Orientation.signs 10 0x653263b0326053b8b37665b360b363b0b360b630)) = box12271_11_gram24_run0 := by decide +kernel

private theorem box12271_11_gram24_run : box12271_11_gram23_left.bind (run row12271Orientation.signs 10 0x653263b0326053b8b37665b360b363b0b360b630) = box12271_11_gram24_run0 :=
  box12271_11_gram24_run0_eq

def box12271_11_gram24 : Tree 12 := .close 10 0x653263b0326053b8b37665b360b363b0b360b630
private theorem box12271_11_gram24_checked : box12271_11_gram24.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram23_left = true :=
  Tree.checkToFrom_close_eq box12271_11_gram24_run (by decide +kernel)

private def box12271_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_11_gram23_right.bind (run row12271Orientation.signs 8 0xb085b0635062605250b865b360b363b0))).map Grid.toRows)
private def box12271_11_gram25_run0 : Option (Grid 12) := box12271_11_gram25_run0Rows.map Grid.ofRows
private theorem box12271_11_gram25_run0_eq : (box12271_11_gram23_right.bind (run row12271Orientation.signs 8 0xb085b0635062605250b865b360b363b0)) = box12271_11_gram25_run0 := by decide +kernel

private theorem box12271_11_gram25_run : box12271_11_gram23_right.bind (run row12271Orientation.signs 8 0xb085b0635062605250b865b360b363b0) = box12271_11_gram25_run0 :=
  box12271_11_gram25_run0_eq

def box12271_11_gram25 : Tree 12 := .close 8 0xb085b0635062605250b865b360b363b0
private theorem box12271_11_gram25_checked : box12271_11_gram25.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram23_right = true :=
  Tree.checkToFrom_close_eq box12271_11_gram25_run (by decide +kernel)

def box12271_11_gram23 : Tree 12 := .split 8 0x60b353b8b386607363b870b863b787b3 0 11 (-29535744953068) box12271_11_gram24 box12271_11_gram25
private theorem box12271_11_gram23_checked : box12271_11_gram23.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box12271_11_gram23_run box12271_11_gram23_left_eq box12271_11_gram23_right_eq box12271_11_gram24_checked box12271_11_gram25_checked

def box12271_11_gram9 : Tree 12 := .split 0 0x0 3 11 (-131280148111517) box12271_11_gram10 box12271_11_gram23
private theorem box12271_11_gram9_checked : box12271_11_gram9.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box12271_11_gram9_run box12271_11_gram9_left_eq box12271_11_gram9_right_eq box12271_11_gram10_checked box12271_11_gram23_checked

def box12271_11_gram1 : Tree 12 := .split 0 0x0 0 11 (-77087116748023) box12271_11_gram2 box12271_11_gram9
theorem box12271_11_gram1_checked : box12271_11_gram1.checkToFrom row12271Orientation.signs (fun _ => false) box12271_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box12271_11_gram1_run box12271_11_gram1_left_eq box12271_11_gram1_right_eq box12271_11_gram2_checked box12271_11_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
