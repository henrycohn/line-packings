module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.Bounds

/-! # Gram checks for row 36653 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_9_gram2_run : box36653_9_gram1_left.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram1_left :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram1_left

private def box36653_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram1_left 0 0 5 8 (-97923039720422) false).map Grid.toRows)
private def box36653_9_gram2_left : Option (Grid 11) := box36653_9_gram2_leftRows.map Grid.ofRows
private theorem box36653_9_gram2_left_eq : splitChild? row36653Orientation.signs box36653_9_gram1_left 0 0 5 8 (-97923039720422) false = box36653_9_gram2_left := by decide +kernel

private def box36653_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram1_left 0 0 5 8 (-97923039720422) true).map Grid.toRows)
private def box36653_9_gram2_right : Option (Grid 11) := box36653_9_gram2_rightRows.map Grid.ofRows
private theorem box36653_9_gram2_right_eq : splitChild? row36653Orientation.signs box36653_9_gram1_left 0 0 5 8 (-97923039720422) true = box36653_9_gram2_right := by decide +kernel

private theorem box36653_9_gram3_run : box36653_9_gram2_left.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram2_left :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram2_left

private def box36653_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram2_left 0 0 0 5 (47626367285479) false).map Grid.toRows)
private def box36653_9_gram3_left : Option (Grid 11) := box36653_9_gram3_leftRows.map Grid.ofRows
private theorem box36653_9_gram3_left_eq : splitChild? row36653Orientation.signs box36653_9_gram2_left 0 0 0 5 (47626367285479) false = box36653_9_gram3_left := by decide +kernel

private def box36653_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram2_left 0 0 0 5 (47626367285479) true).map Grid.toRows)
private def box36653_9_gram3_right : Option (Grid 11) := box36653_9_gram3_rightRows.map Grid.ofRows
private theorem box36653_9_gram3_right_eq : splitChild? row36653Orientation.signs box36653_9_gram2_left 0 0 0 5 (47626367285479) true = box36653_9_gram3_right := by decide +kernel

private def box36653_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram3_left.bind (run row36653Orientation.signs 5 0x50212150a05150212150))).map Grid.toRows)
private def box36653_9_gram4_run0 : Option (Grid 11) := box36653_9_gram4_run0Rows.map Grid.ofRows
private theorem box36653_9_gram4_run0_eq : (box36653_9_gram3_left.bind (run row36653Orientation.signs 5 0x50212150a05150212150)) = box36653_9_gram4_run0 := by decide +kernel

private theorem box36653_9_gram4_run : box36653_9_gram3_left.bind (run row36653Orientation.signs 5 0x50212150a05150212150) = box36653_9_gram4_run0 :=
  box36653_9_gram4_run0_eq

private def box36653_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram4_run0 0 0 0 8 (47626367285479) false).map Grid.toRows)
private def box36653_9_gram4_left : Option (Grid 11) := box36653_9_gram4_leftRows.map Grid.ofRows
private theorem box36653_9_gram4_left_eq : splitChild? row36653Orientation.signs box36653_9_gram4_run0 0 0 0 8 (47626367285479) false = box36653_9_gram4_left := by decide +kernel

private def box36653_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram4_run0 0 0 0 8 (47626367285479) true).map Grid.toRows)
private def box36653_9_gram4_right : Option (Grid 11) := box36653_9_gram4_rightRows.map Grid.ofRows
private theorem box36653_9_gram4_right_eq : splitChild? row36653Orientation.signs box36653_9_gram4_run0 0 0 0 8 (47626367285479) true = box36653_9_gram4_right := by decide +kernel

private def box36653_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram4_left.bind (run row36653Orientation.signs 6 0x50a880a5a083851080a5a083))).map Grid.toRows)
private def box36653_9_gram5_run0 : Option (Grid 11) := box36653_9_gram5_run0Rows.map Grid.ofRows
private theorem box36653_9_gram5_run0_eq : (box36653_9_gram4_left.bind (run row36653Orientation.signs 6 0x50a880a5a083851080a5a083)) = box36653_9_gram5_run0 := by decide +kernel

private theorem box36653_9_gram5_run : box36653_9_gram4_left.bind (run row36653Orientation.signs 6 0x50a880a5a083851080a5a083) = box36653_9_gram5_run0 :=
  box36653_9_gram5_run0_eq

def box36653_9_gram5 : Tree 11 := .close 6 0x50a880a5a083851080a5a083
private theorem box36653_9_gram5_checked : box36653_9_gram5.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram5_run (by decide +kernel)

private def box36653_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram4_right.bind (run row36653Orientation.signs 3 0x8210a0838150))).map Grid.toRows)
private def box36653_9_gram6_run0 : Option (Grid 11) := box36653_9_gram6_run0Rows.map Grid.ofRows
private theorem box36653_9_gram6_run0_eq : (box36653_9_gram4_right.bind (run row36653Orientation.signs 3 0x8210a0838150)) = box36653_9_gram6_run0 := by decide +kernel

private theorem box36653_9_gram6_run : box36653_9_gram4_right.bind (run row36653Orientation.signs 3 0x8210a0838150) = box36653_9_gram6_run0 :=
  box36653_9_gram6_run0_eq

private def box36653_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram6_run0 0 0 5 8 (-148219712155364) false).map Grid.toRows)
private def box36653_9_gram6_left : Option (Grid 11) := box36653_9_gram6_leftRows.map Grid.ofRows
private theorem box36653_9_gram6_left_eq : splitChild? row36653Orientation.signs box36653_9_gram6_run0 0 0 5 8 (-148219712155364) false = box36653_9_gram6_left := by decide +kernel

private def box36653_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram6_run0 0 0 5 8 (-148219712155364) true).map Grid.toRows)
private def box36653_9_gram6_right : Option (Grid 11) := box36653_9_gram6_rightRows.map Grid.ofRows
private theorem box36653_9_gram6_right_eq : splitChild? row36653Orientation.signs box36653_9_gram6_run0 0 0 5 8 (-148219712155364) true = box36653_9_gram6_right := by decide +kernel

private def box36653_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram6_left.bind (run row36653Orientation.signs 3 0x80a5a052a285))).map Grid.toRows)
private def box36653_9_gram7_run0 : Option (Grid 11) := box36653_9_gram7_run0Rows.map Grid.ofRows
private theorem box36653_9_gram7_run0_eq : (box36653_9_gram6_left.bind (run row36653Orientation.signs 3 0x80a5a052a285)) = box36653_9_gram7_run0 := by decide +kernel

private theorem box36653_9_gram7_run : box36653_9_gram6_left.bind (run row36653Orientation.signs 3 0x80a5a052a285) = box36653_9_gram7_run0 :=
  box36653_9_gram7_run0_eq

def box36653_9_gram7 : Tree 11 := .close 3 0x80a5a052a285
private theorem box36653_9_gram7_checked : box36653_9_gram7.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram7_run (by decide +kernel)

private def box36653_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram6_right.bind (run row36653Orientation.signs 3 0x80a5a052a285))).map Grid.toRows)
private def box36653_9_gram8_run0 : Option (Grid 11) := box36653_9_gram8_run0Rows.map Grid.ofRows
private theorem box36653_9_gram8_run0_eq : (box36653_9_gram6_right.bind (run row36653Orientation.signs 3 0x80a5a052a285)) = box36653_9_gram8_run0 := by decide +kernel

private theorem box36653_9_gram8_run : box36653_9_gram6_right.bind (run row36653Orientation.signs 3 0x80a5a052a285) = box36653_9_gram8_run0 :=
  box36653_9_gram8_run0_eq

def box36653_9_gram8 : Tree 11 := .close 3 0x80a5a052a285
private theorem box36653_9_gram8_checked : box36653_9_gram8.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram8_run (by decide +kernel)

def box36653_9_gram6 : Tree 11 := .split 3 0x8210a0838150 5 8 (-148219712155364) box36653_9_gram7 box36653_9_gram8
private theorem box36653_9_gram6_checked : box36653_9_gram6.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram6_run box36653_9_gram6_left_eq box36653_9_gram6_right_eq box36653_9_gram7_checked box36653_9_gram8_checked

def box36653_9_gram4 : Tree 11 := .split 5 0x50212150a05150212150 0 8 (47626367285479) box36653_9_gram5 box36653_9_gram6
private theorem box36653_9_gram4_checked : box36653_9_gram4.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram4_run box36653_9_gram4_left_eq box36653_9_gram4_right_eq box36653_9_gram5_checked box36653_9_gram6_checked

private theorem box36653_9_gram9_run : box36653_9_gram3_right.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram3_right :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram3_right

private def box36653_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram3_right 0 0 0 8 (47626367285479) false).map Grid.toRows)
private def box36653_9_gram9_left : Option (Grid 11) := box36653_9_gram9_leftRows.map Grid.ofRows
private theorem box36653_9_gram9_left_eq : splitChild? row36653Orientation.signs box36653_9_gram3_right 0 0 0 8 (47626367285479) false = box36653_9_gram9_left := by decide +kernel

private def box36653_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram3_right 0 0 0 8 (47626367285479) true).map Grid.toRows)
private def box36653_9_gram9_right : Option (Grid 11) := box36653_9_gram9_rightRows.map Grid.ofRows
private theorem box36653_9_gram9_right_eq : splitChild? row36653Orientation.signs box36653_9_gram3_right 0 0 0 8 (47626367285479) true = box36653_9_gram9_right := by decide +kernel

private def box36653_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram9_left.bind (run row36653Orientation.signs 4 0x82303210a0833180))).map Grid.toRows)
private def box36653_9_gram10_run0 : Option (Grid 11) := box36653_9_gram10_run0Rows.map Grid.ofRows
private theorem box36653_9_gram10_run0_eq : (box36653_9_gram9_left.bind (run row36653Orientation.signs 4 0x82303210a0833180)) = box36653_9_gram10_run0 := by decide +kernel

private theorem box36653_9_gram10_run : box36653_9_gram9_left.bind (run row36653Orientation.signs 4 0x82303210a0833180) = box36653_9_gram10_run0 :=
  box36653_9_gram10_run0_eq

private def box36653_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram10_run0 0 0 5 8 (-148219712155364) false).map Grid.toRows)
private def box36653_9_gram10_left : Option (Grid 11) := box36653_9_gram10_leftRows.map Grid.ofRows
private theorem box36653_9_gram10_left_eq : splitChild? row36653Orientation.signs box36653_9_gram10_run0 0 0 5 8 (-148219712155364) false = box36653_9_gram10_left := by decide +kernel

private def box36653_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram10_run0 0 0 5 8 (-148219712155364) true).map Grid.toRows)
private def box36653_9_gram10_right : Option (Grid 11) := box36653_9_gram10_rightRows.map Grid.ofRows
private theorem box36653_9_gram10_right_eq : splitChild? row36653Orientation.signs box36653_9_gram10_run0 0 0 5 8 (-148219712155364) true = box36653_9_gram10_right := by decide +kernel

private def box36653_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram10_left.bind (run row36653Orientation.signs 2 0xa052a285))).map Grid.toRows)
private def box36653_9_gram11_run0 : Option (Grid 11) := box36653_9_gram11_run0Rows.map Grid.ofRows
private theorem box36653_9_gram11_run0_eq : (box36653_9_gram10_left.bind (run row36653Orientation.signs 2 0xa052a285)) = box36653_9_gram11_run0 := by decide +kernel

private theorem box36653_9_gram11_run : box36653_9_gram10_left.bind (run row36653Orientation.signs 2 0xa052a285) = box36653_9_gram11_run0 :=
  box36653_9_gram11_run0_eq

private def box36653_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram11_run0 0 0 0 8 (22478031068008) false).map Grid.toRows)
private def box36653_9_gram11_left : Option (Grid 11) := box36653_9_gram11_leftRows.map Grid.ofRows
private theorem box36653_9_gram11_left_eq : splitChild? row36653Orientation.signs box36653_9_gram11_run0 0 0 0 8 (22478031068008) false = box36653_9_gram11_left := by decide +kernel

private def box36653_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram11_run0 0 0 0 8 (22478031068008) true).map Grid.toRows)
private def box36653_9_gram11_right : Option (Grid 11) := box36653_9_gram11_rightRows.map Grid.ofRows
private theorem box36653_9_gram11_right_eq : splitChild? row36653Orientation.signs box36653_9_gram11_run0 0 0 0 8 (22478031068008) true = box36653_9_gram11_right := by decide +kernel

private def box36653_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram11_left.bind (run row36653Orientation.signs 3 0x80a5a085a083))).map Grid.toRows)
private def box36653_9_gram12_run0 : Option (Grid 11) := box36653_9_gram12_run0Rows.map Grid.ofRows
private theorem box36653_9_gram12_run0_eq : (box36653_9_gram11_left.bind (run row36653Orientation.signs 3 0x80a5a085a083)) = box36653_9_gram12_run0 := by decide +kernel

private theorem box36653_9_gram12_run : box36653_9_gram11_left.bind (run row36653Orientation.signs 3 0x80a5a085a083) = box36653_9_gram12_run0 :=
  box36653_9_gram12_run0_eq

def box36653_9_gram12 : Tree 11 := .close 3 0x80a5a085a083
private theorem box36653_9_gram12_checked : box36653_9_gram12.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram12_run (by decide +kernel)

private def box36653_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram11_right.bind (run row36653Orientation.signs 4 0x80a5a08585a0a083))).map Grid.toRows)
private def box36653_9_gram13_run0 : Option (Grid 11) := box36653_9_gram13_run0Rows.map Grid.ofRows
private theorem box36653_9_gram13_run0_eq : (box36653_9_gram11_right.bind (run row36653Orientation.signs 4 0x80a5a08585a0a083)) = box36653_9_gram13_run0 := by decide +kernel

private theorem box36653_9_gram13_run : box36653_9_gram11_right.bind (run row36653Orientation.signs 4 0x80a5a08585a0a083) = box36653_9_gram13_run0 :=
  box36653_9_gram13_run0_eq

def box36653_9_gram13 : Tree 11 := .close 4 0x80a5a08585a0a083
private theorem box36653_9_gram13_checked : box36653_9_gram13.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram13_run (by decide +kernel)

def box36653_9_gram11 : Tree 11 := .split 2 0xa052a285 0 8 (22478031068008) box36653_9_gram12 box36653_9_gram13
private theorem box36653_9_gram11_checked : box36653_9_gram11.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram11_run box36653_9_gram11_left_eq box36653_9_gram11_right_eq box36653_9_gram12_checked box36653_9_gram13_checked

private def box36653_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram10_right.bind (run row36653Orientation.signs 2 0xa052a285))).map Grid.toRows)
private def box36653_9_gram14_run0 : Option (Grid 11) := box36653_9_gram14_run0Rows.map Grid.ofRows
private theorem box36653_9_gram14_run0_eq : (box36653_9_gram10_right.bind (run row36653Orientation.signs 2 0xa052a285)) = box36653_9_gram14_run0 := by decide +kernel

private theorem box36653_9_gram14_run : box36653_9_gram10_right.bind (run row36653Orientation.signs 2 0xa052a285) = box36653_9_gram14_run0 :=
  box36653_9_gram14_run0_eq

private def box36653_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram14_run0 0 0 0 5 (72774703502950) false).map Grid.toRows)
private def box36653_9_gram14_left : Option (Grid 11) := box36653_9_gram14_leftRows.map Grid.ofRows
private theorem box36653_9_gram14_left_eq : splitChild? row36653Orientation.signs box36653_9_gram14_run0 0 0 0 5 (72774703502950) false = box36653_9_gram14_left := by decide +kernel

private def box36653_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram14_run0 0 0 0 5 (72774703502950) true).map Grid.toRows)
private def box36653_9_gram14_right : Option (Grid 11) := box36653_9_gram14_rightRows.map Grid.ofRows
private theorem box36653_9_gram14_right_eq : splitChild? row36653Orientation.signs box36653_9_gram14_run0 0 0 0 5 (72774703502950) true = box36653_9_gram14_right := by decide +kernel

private def box36653_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram14_left.bind (run row36653Orientation.signs 8 0xa6535361a68065806120312053a8a38680a5a685a0856085658285a082502150))).map Grid.toRows)
private def box36653_9_gram15_run0 : Option (Grid 11) := box36653_9_gram15_run0Rows.map Grid.ofRows
private theorem box36653_9_gram15_run0_eq : (box36653_9_gram14_left.bind (run row36653Orientation.signs 8 0xa6535361a68065806120312053a8a38680a5a685a0856085658285a082502150)) = box36653_9_gram15_run0 := by decide +kernel

private def box36653_9_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram15_run0.bind (run row36653Orientation.signs 8 0xa6535361a68065806120312053a8a386))).map Grid.toRows)
private def box36653_9_gram15_run8 : Option (Grid 11) := box36653_9_gram15_run8Rows.map Grid.ofRows
private theorem box36653_9_gram15_run8_eq : (box36653_9_gram15_run0.bind (run row36653Orientation.signs 8 0xa6535361a68065806120312053a8a386)) = box36653_9_gram15_run8 := by decide +kernel

private theorem box36653_9_gram15_run : box36653_9_gram14_left.bind (run row36653Orientation.signs 16 0xa6535361a68065806120312053a8a38680a5a685a0856085658285a082502150) = box36653_9_gram15_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0xa6535361a68065806120312053a8a38680a5a685a0856085658285a082502150 box36653_9_gram15_run0_eq (box36653_9_gram15_run8_eq)

def box36653_9_gram15 : Tree 11 := .close 16 0xa6535361a68065806120312053a8a38680a5a685a0856085658285a082502150
private theorem box36653_9_gram15_checked : box36653_9_gram15.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram15_run (by decide +kernel)

private def box36653_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram14_right.bind (run row36653Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box36653_9_gram16_run0 : Option (Grid 11) := box36653_9_gram16_run0Rows.map Grid.ofRows
private theorem box36653_9_gram16_run0_eq : (box36653_9_gram14_right.bind (run row36653Orientation.signs 2 0x31202150)) = box36653_9_gram16_run0 := by decide +kernel

private theorem box36653_9_gram16_run : box36653_9_gram14_right.bind (run row36653Orientation.signs 2 0x31202150) = box36653_9_gram16_run0 :=
  box36653_9_gram16_run0_eq

private def box36653_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram16_run0 0 0 5 8 (-123071375937893) false).map Grid.toRows)
private def box36653_9_gram16_left : Option (Grid 11) := box36653_9_gram16_leftRows.map Grid.ofRows
private theorem box36653_9_gram16_left_eq : splitChild? row36653Orientation.signs box36653_9_gram16_run0 0 0 5 8 (-123071375937893) false = box36653_9_gram16_left := by decide +kernel

private def box36653_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram16_run0 0 0 5 8 (-123071375937893) true).map Grid.toRows)
private def box36653_9_gram16_right : Option (Grid 11) := box36653_9_gram16_rightRows.map Grid.ofRows
private theorem box36653_9_gram16_right_eq : splitChild? row36653Orientation.signs box36653_9_gram16_run0 0 0 5 8 (-123071375937893) true = box36653_9_gram16_right := by decide +kernel

private def box36653_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram16_left.bind (run row36653Orientation.signs 8 0x531053a850a880a5a08385a0a380318080a5a085))).map Grid.toRows)
private def box36653_9_gram17_run0 : Option (Grid 11) := box36653_9_gram17_run0Rows.map Grid.ofRows
private theorem box36653_9_gram17_run0_eq : (box36653_9_gram16_left.bind (run row36653Orientation.signs 8 0x531053a850a880a5a08385a0a380318080a5a085)) = box36653_9_gram17_run0 := by decide +kernel

private def box36653_9_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram17_run0.bind (run row36653Orientation.signs 2 0x531053a8))).map Grid.toRows)
private def box36653_9_gram17_run8 : Option (Grid 11) := box36653_9_gram17_run8Rows.map Grid.ofRows
private theorem box36653_9_gram17_run8_eq : (box36653_9_gram17_run0.bind (run row36653Orientation.signs 2 0x531053a8)) = box36653_9_gram17_run8 := by decide +kernel

private theorem box36653_9_gram17_run : box36653_9_gram16_left.bind (run row36653Orientation.signs 10 0x531053a850a880a5a08385a0a380318080a5a085) = box36653_9_gram17_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x531053a850a880a5a08385a0a380318080a5a085 box36653_9_gram17_run0_eq (box36653_9_gram17_run8_eq)

def box36653_9_gram17 : Tree 11 := .close 10 0x531053a850a880a5a08385a0a380318080a5a085
private theorem box36653_9_gram17_checked : box36653_9_gram17.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram16_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram17_run (by decide +kernel)

private def box36653_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram16_right.bind (run row36653Orientation.signs 8 0x531053a8a35231525310321053a8a386a685a2856582318082508150))).map Grid.toRows)
private def box36653_9_gram18_run0 : Option (Grid 11) := box36653_9_gram18_run0Rows.map Grid.ofRows
private theorem box36653_9_gram18_run0_eq : (box36653_9_gram16_right.bind (run row36653Orientation.signs 8 0x531053a8a35231525310321053a8a386a685a2856582318082508150)) = box36653_9_gram18_run0 := by decide +kernel

private def box36653_9_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram18_run0.bind (run row36653Orientation.signs 6 0x531053a8a352315253103210))).map Grid.toRows)
private def box36653_9_gram18_run8 : Option (Grid 11) := box36653_9_gram18_run8Rows.map Grid.ofRows
private theorem box36653_9_gram18_run8_eq : (box36653_9_gram18_run0.bind (run row36653Orientation.signs 6 0x531053a8a352315253103210)) = box36653_9_gram18_run8 := by decide +kernel

private theorem box36653_9_gram18_run : box36653_9_gram16_right.bind (run row36653Orientation.signs 14 0x531053a8a35231525310321053a8a386a685a2856582318082508150) = box36653_9_gram18_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x531053a8a35231525310321053a8a386a685a2856582318082508150 box36653_9_gram18_run0_eq (box36653_9_gram18_run8_eq)

def box36653_9_gram18 : Tree 11 := .close 14 0x531053a8a35231525310321053a8a386a685a2856582318082508150
private theorem box36653_9_gram18_checked : box36653_9_gram18.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram18_run (by decide +kernel)

def box36653_9_gram16 : Tree 11 := .split 2 0x31202150 5 8 (-123071375937893) box36653_9_gram17 box36653_9_gram18
private theorem box36653_9_gram16_checked : box36653_9_gram16.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram14_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram16_run box36653_9_gram16_left_eq box36653_9_gram16_right_eq box36653_9_gram17_checked box36653_9_gram18_checked

def box36653_9_gram14 : Tree 11 := .split 2 0xa052a285 0 5 (72774703502950) box36653_9_gram15 box36653_9_gram16
private theorem box36653_9_gram14_checked : box36653_9_gram14.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram14_run box36653_9_gram14_left_eq box36653_9_gram14_right_eq box36653_9_gram15_checked box36653_9_gram16_checked

def box36653_9_gram10 : Tree 11 := .split 4 0x82303210a0833180 5 8 (-148219712155364) box36653_9_gram11 box36653_9_gram14
private theorem box36653_9_gram10_checked : box36653_9_gram10.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram9_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram10_run box36653_9_gram10_left_eq box36653_9_gram10_right_eq box36653_9_gram11_checked box36653_9_gram14_checked

private def box36653_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram9_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_9_gram19_run0 : Option (Grid 11) := box36653_9_gram19_run0Rows.map Grid.ofRows
private theorem box36653_9_gram19_run0_eq : (box36653_9_gram9_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_9_gram19_run0 := by decide +kernel

private theorem box36653_9_gram19_run : box36653_9_gram9_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_9_gram19_run0 :=
  box36653_9_gram19_run0_eq

private def box36653_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram19_run0 0 0 5 8 (-148219712155364) false).map Grid.toRows)
private def box36653_9_gram19_left : Option (Grid 11) := box36653_9_gram19_leftRows.map Grid.ofRows
private theorem box36653_9_gram19_left_eq : splitChild? row36653Orientation.signs box36653_9_gram19_run0 0 0 5 8 (-148219712155364) false = box36653_9_gram19_left := by decide +kernel

private def box36653_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram19_run0 0 0 5 8 (-148219712155364) true).map Grid.toRows)
private def box36653_9_gram19_right : Option (Grid 11) := box36653_9_gram19_rightRows.map Grid.ofRows
private theorem box36653_9_gram19_right_eq : splitChild? row36653Orientation.signs box36653_9_gram19_run0 0 0 5 8 (-148219712155364) true = box36653_9_gram19_right := by decide +kernel

private def box36653_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram19_left.bind (run row36653Orientation.signs 6 0xa685a285821065a854a88150))).map Grid.toRows)
private def box36653_9_gram20_run0 : Option (Grid 11) := box36653_9_gram20_run0Rows.map Grid.ofRows
private theorem box36653_9_gram20_run0_eq : (box36653_9_gram19_left.bind (run row36653Orientation.signs 6 0xa685a285821065a854a88150)) = box36653_9_gram20_run0 := by decide +kernel

private theorem box36653_9_gram20_run : box36653_9_gram19_left.bind (run row36653Orientation.signs 6 0xa685a285821065a854a88150) = box36653_9_gram20_run0 :=
  box36653_9_gram20_run0_eq

private def box36653_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram20_run0 0 0 0 5 (72774703502950) false).map Grid.toRows)
private def box36653_9_gram20_left : Option (Grid 11) := box36653_9_gram20_leftRows.map Grid.ofRows
private theorem box36653_9_gram20_left_eq : splitChild? row36653Orientation.signs box36653_9_gram20_run0 0 0 0 5 (72774703502950) false = box36653_9_gram20_left := by decide +kernel

private def box36653_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram20_run0 0 0 0 5 (72774703502950) true).map Grid.toRows)
private def box36653_9_gram20_right : Option (Grid 11) := box36653_9_gram20_rightRows.map Grid.ofRows
private theorem box36653_9_gram20_right_eq : splitChild? row36653Orientation.signs box36653_9_gram20_run0 0 0 0 5 (72774703502950) true = box36653_9_gram20_right := by decide +kernel

private def box36653_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram20_left.bind (run row36653Orientation.signs 7 0x50a880a5a054541040a5a0524051))).map Grid.toRows)
private def box36653_9_gram21_run0 : Option (Grid 11) := box36653_9_gram21_run0Rows.map Grid.ofRows
private theorem box36653_9_gram21_run0_eq : (box36653_9_gram20_left.bind (run row36653Orientation.signs 7 0x50a880a5a054541040a5a0524051)) = box36653_9_gram21_run0 := by decide +kernel

private theorem box36653_9_gram21_run : box36653_9_gram20_left.bind (run row36653Orientation.signs 7 0x50a880a5a054541040a5a0524051) = box36653_9_gram21_run0 :=
  box36653_9_gram21_run0_eq

def box36653_9_gram21 : Tree 11 := .close 7 0x50a880a5a054541040a5a0524051
private theorem box36653_9_gram21_checked : box36653_9_gram21.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram20_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram21_run (by decide +kernel)

private def box36653_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram20_right.bind (run row36653Orientation.signs 7 0xa054a052a2858210605281502150))).map Grid.toRows)
private def box36653_9_gram22_run0 : Option (Grid 11) := box36653_9_gram22_run0Rows.map Grid.ofRows
private theorem box36653_9_gram22_run0_eq : (box36653_9_gram20_right.bind (run row36653Orientation.signs 7 0xa054a052a2858210605281502150)) = box36653_9_gram22_run0 := by decide +kernel

private theorem box36653_9_gram22_run : box36653_9_gram20_right.bind (run row36653Orientation.signs 7 0xa054a052a2858210605281502150) = box36653_9_gram22_run0 :=
  box36653_9_gram22_run0_eq

private def box36653_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram22_run0 0 0 0 8 (72774703502950) false).map Grid.toRows)
private def box36653_9_gram22_left : Option (Grid 11) := box36653_9_gram22_leftRows.map Grid.ofRows
private theorem box36653_9_gram22_left_eq : splitChild? row36653Orientation.signs box36653_9_gram22_run0 0 0 0 8 (72774703502950) false = box36653_9_gram22_left := by decide +kernel

private def box36653_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram22_run0 0 0 0 8 (72774703502950) true).map Grid.toRows)
private def box36653_9_gram22_right : Option (Grid 11) := box36653_9_gram22_rightRows.map Grid.ofRows
private theorem box36653_9_gram22_right_eq : splitChild? row36653Orientation.signs box36653_9_gram22_run0 0 0 0 8 (72774703502950) true = box36653_9_gram22_right := by decide +kernel

private def box36653_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram22_left.bind (run row36653Orientation.signs 8 0x5380536063506530531053a850a8a38680a5a085a08385a0a68031808150))).map Grid.toRows)
private def box36653_9_gram23_run0 : Option (Grid 11) := box36653_9_gram23_run0Rows.map Grid.ofRows
private theorem box36653_9_gram23_run0_eq : (box36653_9_gram22_left.bind (run row36653Orientation.signs 8 0x5380536063506530531053a850a8a38680a5a085a08385a0a68031808150)) = box36653_9_gram23_run0 := by decide +kernel

private def box36653_9_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram23_run0.bind (run row36653Orientation.signs 7 0x5380536063506530531053a850a8))).map Grid.toRows)
private def box36653_9_gram23_run8 : Option (Grid 11) := box36653_9_gram23_run8Rows.map Grid.ofRows
private theorem box36653_9_gram23_run8_eq : (box36653_9_gram23_run0.bind (run row36653Orientation.signs 7 0x5380536063506530531053a850a8)) = box36653_9_gram23_run8 := by decide +kernel

private theorem box36653_9_gram23_run : box36653_9_gram22_left.bind (run row36653Orientation.signs 15 0x5380536063506530531053a850a8a38680a5a085a08385a0a68031808150) = box36653_9_gram23_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x5380536063506530531053a850a8a38680a5a085a08385a0a68031808150 box36653_9_gram23_run0_eq (box36653_9_gram23_run8_eq)

def box36653_9_gram23 : Tree 11 := .close 15 0x5380536063506530531053a850a8a38680a5a085a08385a0a68031808150
private theorem box36653_9_gram23_checked : box36653_9_gram23.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram22_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram23_run (by decide +kernel)

private def box36653_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram22_right.bind (run row36653Orientation.signs 8 0xa08580a3a083a380a360a386a680a6828210a285a085a08381508210))).map Grid.toRows)
private def box36653_9_gram24_run0 : Option (Grid 11) := box36653_9_gram24_run0Rows.map Grid.ofRows
private theorem box36653_9_gram24_run0_eq : (box36653_9_gram22_right.bind (run row36653Orientation.signs 8 0xa08580a3a083a380a360a386a680a6828210a285a085a08381508210)) = box36653_9_gram24_run0 := by decide +kernel

private def box36653_9_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram24_run0.bind (run row36653Orientation.signs 6 0xa08580a3a083a380a360a386))).map Grid.toRows)
private def box36653_9_gram24_run8 : Option (Grid 11) := box36653_9_gram24_run8Rows.map Grid.ofRows
private theorem box36653_9_gram24_run8_eq : (box36653_9_gram24_run0.bind (run row36653Orientation.signs 6 0xa08580a3a083a380a360a386)) = box36653_9_gram24_run8 := by decide +kernel

private theorem box36653_9_gram24_run : box36653_9_gram22_right.bind (run row36653Orientation.signs 14 0xa08580a3a083a380a360a386a680a6828210a285a085a08381508210) = box36653_9_gram24_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0xa08580a3a083a380a360a386a680a6828210a285a085a08381508210 box36653_9_gram24_run0_eq (box36653_9_gram24_run8_eq)

def box36653_9_gram24 : Tree 11 := .close 14 0xa08580a3a083a380a360a386a680a6828210a285a085a08381508210
private theorem box36653_9_gram24_checked : box36653_9_gram24.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram22_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram24_run (by decide +kernel)

def box36653_9_gram22 : Tree 11 := .split 7 0xa054a052a2858210605281502150 0 8 (72774703502950) box36653_9_gram23 box36653_9_gram24
private theorem box36653_9_gram22_checked : box36653_9_gram22.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram20_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram22_run box36653_9_gram22_left_eq box36653_9_gram22_right_eq box36653_9_gram23_checked box36653_9_gram24_checked

def box36653_9_gram20 : Tree 11 := .split 6 0xa685a285821065a854a88150 0 5 (72774703502950) box36653_9_gram21 box36653_9_gram22
private theorem box36653_9_gram20_checked : box36653_9_gram20.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram19_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram20_run box36653_9_gram20_left_eq box36653_9_gram20_right_eq box36653_9_gram21_checked box36653_9_gram22_checked

private theorem box36653_9_gram25_run : box36653_9_gram19_right.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram19_right :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram19_right

private def box36653_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram19_right 0 0 0 5 (72774703502950) false).map Grid.toRows)
private def box36653_9_gram25_left : Option (Grid 11) := box36653_9_gram25_leftRows.map Grid.ofRows
private theorem box36653_9_gram25_left_eq : splitChild? row36653Orientation.signs box36653_9_gram19_right 0 0 0 5 (72774703502950) false = box36653_9_gram25_left := by decide +kernel

private def box36653_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram19_right 0 0 0 5 (72774703502950) true).map Grid.toRows)
private def box36653_9_gram25_right : Option (Grid 11) := box36653_9_gram25_rightRows.map Grid.ofRows
private theorem box36653_9_gram25_right_eq : splitChild? row36653Orientation.signs box36653_9_gram19_right 0 0 0 5 (72774703502950) true = box36653_9_gram25_right := by decide +kernel

private def box36653_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram25_left.bind (run row36653Orientation.signs 2 0xa052a285))).map Grid.toRows)
private def box36653_9_gram26_run0 : Option (Grid 11) := box36653_9_gram26_run0Rows.map Grid.ofRows
private theorem box36653_9_gram26_run0_eq : (box36653_9_gram25_left.bind (run row36653Orientation.signs 2 0xa052a285)) = box36653_9_gram26_run0 := by decide +kernel

private theorem box36653_9_gram26_run : box36653_9_gram25_left.bind (run row36653Orientation.signs 2 0xa052a285) = box36653_9_gram26_run0 :=
  box36653_9_gram26_run0_eq

private def box36653_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram26_run0 0 0 0 8 (72774703502950) false).map Grid.toRows)
private def box36653_9_gram26_left : Option (Grid 11) := box36653_9_gram26_leftRows.map Grid.ofRows
private theorem box36653_9_gram26_left_eq : splitChild? row36653Orientation.signs box36653_9_gram26_run0 0 0 0 8 (72774703502950) false = box36653_9_gram26_left := by decide +kernel

private def box36653_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram26_run0 0 0 0 8 (72774703502950) true).map Grid.toRows)
private def box36653_9_gram26_right : Option (Grid 11) := box36653_9_gram26_rightRows.map Grid.ofRows
private theorem box36653_9_gram26_right_eq : splitChild? row36653Orientation.signs box36653_9_gram26_run0 0 0 0 8 (72774703502950) true = box36653_9_gram26_right := by decide +kernel

private def box36653_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram26_left.bind (run row36653Orientation.signs 3 0xa085a08385a0))).map Grid.toRows)
private def box36653_9_gram27_run0 : Option (Grid 11) := box36653_9_gram27_run0Rows.map Grid.ofRows
private theorem box36653_9_gram27_run0_eq : (box36653_9_gram26_left.bind (run row36653Orientation.signs 3 0xa085a08385a0)) = box36653_9_gram27_run0 := by decide +kernel

private theorem box36653_9_gram27_run : box36653_9_gram26_left.bind (run row36653Orientation.signs 3 0xa085a08385a0) = box36653_9_gram27_run0 :=
  box36653_9_gram27_run0_eq

def box36653_9_gram27 : Tree 11 := .close 3 0xa085a08385a0
private theorem box36653_9_gram27_checked : box36653_9_gram27.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram27_run (by decide +kernel)

private def box36653_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram26_right.bind (run row36653Orientation.signs 8 0x80a5a08550a8a052a285a08382508210))).map Grid.toRows)
private def box36653_9_gram28_run0 : Option (Grid 11) := box36653_9_gram28_run0Rows.map Grid.ofRows
private theorem box36653_9_gram28_run0_eq : (box36653_9_gram26_right.bind (run row36653Orientation.signs 8 0x80a5a08550a8a052a285a08382508210)) = box36653_9_gram28_run0 := by decide +kernel

private theorem box36653_9_gram28_run : box36653_9_gram26_right.bind (run row36653Orientation.signs 8 0x80a5a08550a8a052a285a08382508210) = box36653_9_gram28_run0 :=
  box36653_9_gram28_run0_eq

def box36653_9_gram28 : Tree 11 := .close 8 0x80a5a08550a8a052a285a08382508210
private theorem box36653_9_gram28_checked : box36653_9_gram28.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram28_run (by decide +kernel)

def box36653_9_gram26 : Tree 11 := .split 2 0xa052a285 0 8 (72774703502950) box36653_9_gram27 box36653_9_gram28
private theorem box36653_9_gram26_checked : box36653_9_gram26.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram25_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram26_run box36653_9_gram26_left_eq box36653_9_gram26_right_eq box36653_9_gram27_checked box36653_9_gram28_checked

private def box36653_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram25_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_9_gram29_run0 : Option (Grid 11) := box36653_9_gram29_run0Rows.map Grid.ofRows
private theorem box36653_9_gram29_run0_eq : (box36653_9_gram25_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_9_gram29_run0 := by decide +kernel

private theorem box36653_9_gram29_run : box36653_9_gram25_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_9_gram29_run0 :=
  box36653_9_gram29_run0_eq

private def box36653_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram29_run0 0 0 0 8 (72774703502950) false).map Grid.toRows)
private def box36653_9_gram29_left : Option (Grid 11) := box36653_9_gram29_leftRows.map Grid.ofRows
private theorem box36653_9_gram29_left_eq : splitChild? row36653Orientation.signs box36653_9_gram29_run0 0 0 0 8 (72774703502950) false = box36653_9_gram29_left := by decide +kernel

private def box36653_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram29_run0 0 0 0 8 (72774703502950) true).map Grid.toRows)
private def box36653_9_gram29_right : Option (Grid 11) := box36653_9_gram29_rightRows.map Grid.ofRows
private theorem box36653_9_gram29_right_eq : splitChild? row36653Orientation.signs box36653_9_gram29_run0 0 0 0 8 (72774703502950) true = box36653_9_gram29_right := by decide +kernel

private def box36653_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram29_left.bind (run row36653Orientation.signs 6 0x80a5a085a052a28582108150))).map Grid.toRows)
private def box36653_9_gram30_run0 : Option (Grid 11) := box36653_9_gram30_run0Rows.map Grid.ofRows
private theorem box36653_9_gram30_run0_eq : (box36653_9_gram29_left.bind (run row36653Orientation.signs 6 0x80a5a085a052a28582108150)) = box36653_9_gram30_run0 := by decide +kernel

private theorem box36653_9_gram30_run : box36653_9_gram29_left.bind (run row36653Orientation.signs 6 0x80a5a085a052a28582108150) = box36653_9_gram30_run0 :=
  box36653_9_gram30_run0_eq

def box36653_9_gram30 : Tree 11 := .close 6 0x80a5a085a052a28582108150
private theorem box36653_9_gram30_checked : box36653_9_gram30.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram29_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram30_run (by decide +kernel)

private def box36653_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram29_right.bind (run row36653Orientation.signs 3 0xa052a2858210))).map Grid.toRows)
private def box36653_9_gram31_run0 : Option (Grid 11) := box36653_9_gram31_run0Rows.map Grid.ofRows
private theorem box36653_9_gram31_run0_eq : (box36653_9_gram29_right.bind (run row36653Orientation.signs 3 0xa052a2858210)) = box36653_9_gram31_run0 := by decide +kernel

private theorem box36653_9_gram31_run : box36653_9_gram29_right.bind (run row36653Orientation.signs 3 0xa052a2858210) = box36653_9_gram31_run0 :=
  box36653_9_gram31_run0_eq

private def box36653_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram31_run0 0 0 5 8 (-123071375937893) false).map Grid.toRows)
private def box36653_9_gram31_left : Option (Grid 11) := box36653_9_gram31_leftRows.map Grid.ofRows
private theorem box36653_9_gram31_left_eq : splitChild? row36653Orientation.signs box36653_9_gram31_run0 0 0 5 8 (-123071375937893) false = box36653_9_gram31_left := by decide +kernel

private def box36653_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram31_run0 0 0 5 8 (-123071375937893) true).map Grid.toRows)
private def box36653_9_gram31_right : Option (Grid 11) := box36653_9_gram31_rightRows.map Grid.ofRows
private theorem box36653_9_gram31_right_eq : splitChild? row36653Orientation.signs box36653_9_gram31_run0 0 0 5 8 (-123071375937893) true = box36653_9_gram31_right := by decide +kernel

private def box36653_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram31_left.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_9_gram32_run0 : Option (Grid 11) := box36653_9_gram32_run0Rows.map Grid.ofRows
private theorem box36653_9_gram32_run0_eq : (box36653_9_gram31_left.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_9_gram32_run0 := by decide +kernel

private theorem box36653_9_gram32_run : box36653_9_gram31_left.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_9_gram32_run0 :=
  box36653_9_gram32_run0_eq

def box36653_9_gram32 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_9_gram32_checked : box36653_9_gram32.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram31_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram32_run (by decide +kernel)

private def box36653_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram31_right.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_9_gram33_run0 : Option (Grid 11) := box36653_9_gram33_run0Rows.map Grid.ofRows
private theorem box36653_9_gram33_run0_eq : (box36653_9_gram31_right.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_9_gram33_run0 := by decide +kernel

private theorem box36653_9_gram33_run : box36653_9_gram31_right.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_9_gram33_run0 :=
  box36653_9_gram33_run0_eq

def box36653_9_gram33 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_9_gram33_checked : box36653_9_gram33.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram31_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram33_run (by decide +kernel)

def box36653_9_gram31 : Tree 11 := .split 3 0xa052a2858210 5 8 (-123071375937893) box36653_9_gram32 box36653_9_gram33
private theorem box36653_9_gram31_checked : box36653_9_gram31.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram29_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram31_run box36653_9_gram31_left_eq box36653_9_gram31_right_eq box36653_9_gram32_checked box36653_9_gram33_checked

def box36653_9_gram29 : Tree 11 := .split 1 0x2150 0 8 (72774703502950) box36653_9_gram30 box36653_9_gram31
private theorem box36653_9_gram29_checked : box36653_9_gram29.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram25_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram29_run box36653_9_gram29_left_eq box36653_9_gram29_right_eq box36653_9_gram30_checked box36653_9_gram31_checked

def box36653_9_gram25 : Tree 11 := .split 0 0x0 0 5 (72774703502950) box36653_9_gram26 box36653_9_gram29
private theorem box36653_9_gram25_checked : box36653_9_gram25.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram19_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram25_run box36653_9_gram25_left_eq box36653_9_gram25_right_eq box36653_9_gram26_checked box36653_9_gram29_checked

def box36653_9_gram19 : Tree 11 := .split 1 0xa083 5 8 (-148219712155364) box36653_9_gram20 box36653_9_gram25
private theorem box36653_9_gram19_checked : box36653_9_gram19.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram9_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram19_run box36653_9_gram19_left_eq box36653_9_gram19_right_eq box36653_9_gram20_checked box36653_9_gram25_checked

def box36653_9_gram9 : Tree 11 := .split 0 0x0 0 8 (47626367285479) box36653_9_gram10 box36653_9_gram19
private theorem box36653_9_gram9_checked : box36653_9_gram9.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram9_run box36653_9_gram9_left_eq box36653_9_gram9_right_eq box36653_9_gram10_checked box36653_9_gram19_checked

def box36653_9_gram3 : Tree 11 := .split 0 0x0 0 5 (47626367285479) box36653_9_gram4 box36653_9_gram9
private theorem box36653_9_gram3_checked : box36653_9_gram3.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram3_run box36653_9_gram3_left_eq box36653_9_gram3_right_eq box36653_9_gram4_checked box36653_9_gram9_checked

private theorem box36653_9_gram34_run : box36653_9_gram2_right.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram2_right :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram2_right

private def box36653_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram2_right 0 0 5 8 (-47626367285480) false).map Grid.toRows)
private def box36653_9_gram34_left : Option (Grid 11) := box36653_9_gram34_leftRows.map Grid.ofRows
private theorem box36653_9_gram34_left_eq : splitChild? row36653Orientation.signs box36653_9_gram2_right 0 0 5 8 (-47626367285480) false = box36653_9_gram34_left := by decide +kernel

private def box36653_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram2_right 0 0 5 8 (-47626367285480) true).map Grid.toRows)
private def box36653_9_gram34_right : Option (Grid 11) := box36653_9_gram34_rightRows.map Grid.ofRows
private theorem box36653_9_gram34_right_eq : splitChild? row36653Orientation.signs box36653_9_gram2_right 0 0 5 8 (-47626367285480) true = box36653_9_gram34_right := by decide +kernel

private def box36653_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram34_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_9_gram35_run0 : Option (Grid 11) := box36653_9_gram35_run0Rows.map Grid.ofRows
private theorem box36653_9_gram35_run0_eq : (box36653_9_gram34_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_9_gram35_run0 := by decide +kernel

private theorem box36653_9_gram35_run : box36653_9_gram34_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_9_gram35_run0 :=
  box36653_9_gram35_run0_eq

private def box36653_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram35_run0 0 0 0 5 (47626367285479) false).map Grid.toRows)
private def box36653_9_gram35_left : Option (Grid 11) := box36653_9_gram35_leftRows.map Grid.ofRows
private theorem box36653_9_gram35_left_eq : splitChild? row36653Orientation.signs box36653_9_gram35_run0 0 0 0 5 (47626367285479) false = box36653_9_gram35_left := by decide +kernel

private def box36653_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram35_run0 0 0 0 5 (47626367285479) true).map Grid.toRows)
private def box36653_9_gram35_right : Option (Grid 11) := box36653_9_gram35_rightRows.map Grid.ofRows
private theorem box36653_9_gram35_right_eq : splitChild? row36653Orientation.signs box36653_9_gram35_run0 0 0 0 5 (47626367285479) true = box36653_9_gram35_right := by decide +kernel

private def box36653_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram35_left.bind (run row36653Orientation.signs 8 0xa2858250805350212150531050212150312050212150))).map Grid.toRows)
private def box36653_9_gram36_run0 : Option (Grid 11) := box36653_9_gram36_run0Rows.map Grid.ofRows
private theorem box36653_9_gram36_run0_eq : (box36653_9_gram35_left.bind (run row36653Orientation.signs 8 0xa2858250805350212150531050212150312050212150)) = box36653_9_gram36_run0 := by decide +kernel

private def box36653_9_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram36_run0.bind (run row36653Orientation.signs 3 0xa28582508053))).map Grid.toRows)
private def box36653_9_gram36_run8 : Option (Grid 11) := box36653_9_gram36_run8Rows.map Grid.ofRows
private theorem box36653_9_gram36_run8_eq : (box36653_9_gram36_run0.bind (run row36653Orientation.signs 3 0xa28582508053)) = box36653_9_gram36_run8 := by decide +kernel

private theorem box36653_9_gram36_run : box36653_9_gram35_left.bind (run row36653Orientation.signs 11 0xa2858250805350212150531050212150312050212150) = box36653_9_gram36_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0xa2858250805350212150531050212150312050212150 box36653_9_gram36_run0_eq (box36653_9_gram36_run8_eq)

private def box36653_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram36_run8 0 0 0 8 (42753641264909) false).map Grid.toRows)
private def box36653_9_gram36_left : Option (Grid 11) := box36653_9_gram36_leftRows.map Grid.ofRows
private theorem box36653_9_gram36_left_eq : splitChild? row36653Orientation.signs box36653_9_gram36_run8 0 0 0 8 (42753641264909) false = box36653_9_gram36_left := by decide +kernel

private def box36653_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram36_run8 0 0 0 8 (42753641264909) true).map Grid.toRows)
private def box36653_9_gram36_right : Option (Grid 11) := box36653_9_gram36_rightRows.map Grid.ofRows
private theorem box36653_9_gram36_right_eq : splitChild? row36653Orientation.signs box36653_9_gram36_run8 0 0 0 8 (42753641264909) true = box36653_9_gram36_right := by decide +kernel

private def box36653_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram36_left.bind (run row36653Orientation.signs 8 0x85a08560652080a5a0856085a0836582a0528250))).map Grid.toRows)
private def box36653_9_gram37_run0 : Option (Grid 11) := box36653_9_gram37_run0Rows.map Grid.ofRows
private theorem box36653_9_gram37_run0_eq : (box36653_9_gram36_left.bind (run row36653Orientation.signs 8 0x85a08560652080a5a0856085a0836582a0528250)) = box36653_9_gram37_run0 := by decide +kernel

private def box36653_9_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram37_run0.bind (run row36653Orientation.signs 2 0x85a08560))).map Grid.toRows)
private def box36653_9_gram37_run8 : Option (Grid 11) := box36653_9_gram37_run8Rows.map Grid.ofRows
private theorem box36653_9_gram37_run8_eq : (box36653_9_gram37_run0.bind (run row36653Orientation.signs 2 0x85a08560)) = box36653_9_gram37_run8 := by decide +kernel

private theorem box36653_9_gram37_run : box36653_9_gram36_left.bind (run row36653Orientation.signs 10 0x85a08560652080a5a0856085a0836582a0528250) = box36653_9_gram37_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x85a08560652080a5a0856085a0836582a0528250 box36653_9_gram37_run0_eq (box36653_9_gram37_run8_eq)

def box36653_9_gram37 : Tree 11 := .close 10 0x85a08560652080a5a0856085a0836582a0528250
private theorem box36653_9_gram37_checked : box36653_9_gram37.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram36_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram37_run (by decide +kernel)

private def box36653_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram36_right.bind (run row36653Orientation.signs 8 0xa054a0838053a342a042425140515480853053203210a285a0524081318082508150))).map Grid.toRows)
private def box36653_9_gram38_run0 : Option (Grid 11) := box36653_9_gram38_run0Rows.map Grid.ofRows
private theorem box36653_9_gram38_run0_eq : (box36653_9_gram36_right.bind (run row36653Orientation.signs 8 0xa054a0838053a342a042425140515480853053203210a285a0524081318082508150)) = box36653_9_gram38_run0 := by decide +kernel

private def box36653_9_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram38_run0.bind (run row36653Orientation.signs 8 0xa054a0838053a342a0424251405154808530))).map Grid.toRows)
private def box36653_9_gram38_run8 : Option (Grid 11) := box36653_9_gram38_run8Rows.map Grid.ofRows
private theorem box36653_9_gram38_run8_eq : (box36653_9_gram38_run0.bind (run row36653Orientation.signs 8 0xa054a0838053a342a0424251405154808530)) = box36653_9_gram38_run8 := by decide +kernel

private def box36653_9_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram38_run8.bind (run row36653Orientation.signs 1 0xa054))).map Grid.toRows)
private def box36653_9_gram38_run16 : Option (Grid 11) := box36653_9_gram38_run16Rows.map Grid.ofRows
private theorem box36653_9_gram38_run16_eq : (box36653_9_gram38_run8.bind (run row36653Orientation.signs 1 0xa054)) = box36653_9_gram38_run16 := by decide +kernel

private theorem box36653_9_gram38_run : box36653_9_gram36_right.bind (run row36653Orientation.signs 17 0xa054a0838053a342a042425140515480853053203210a285a0524081318082508150) = box36653_9_gram38_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0xa054a0838053a342a042425140515480853053203210a285a0524081318082508150 box36653_9_gram38_run0_eq (run_from_eq row36653Orientation.signs 8 1 0xa054a0838053a342a0424251405154808530 box36653_9_gram38_run8_eq (box36653_9_gram38_run16_eq))

def box36653_9_gram38 : Tree 11 := .close 17 0xa054a0838053a342a042425140515480853053203210a285a0524081318082508150
private theorem box36653_9_gram38_checked : box36653_9_gram38.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram36_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram38_run (by decide +kernel)

def box36653_9_gram36 : Tree 11 := .split 11 0xa2858250805350212150531050212150312050212150 0 8 (42753641264909) box36653_9_gram37 box36653_9_gram38
private theorem box36653_9_gram36_checked : box36653_9_gram36.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram35_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram36_run box36653_9_gram36_left_eq box36653_9_gram36_right_eq box36653_9_gram37_checked box36653_9_gram38_checked

private def box36653_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram35_right.bind (run row36653Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box36653_9_gram39_run0 : Option (Grid 11) := box36653_9_gram39_run0Rows.map Grid.ofRows
private theorem box36653_9_gram39_run0_eq : (box36653_9_gram35_right.bind (run row36653Orientation.signs 2 0x31202150)) = box36653_9_gram39_run0 := by decide +kernel

private theorem box36653_9_gram39_run : box36653_9_gram35_right.bind (run row36653Orientation.signs 2 0x31202150) = box36653_9_gram39_run0 :=
  box36653_9_gram39_run0_eq

private def box36653_9_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram39_run0 0 0 0 8 (47626367285479) false).map Grid.toRows)
private def box36653_9_gram39_left : Option (Grid 11) := box36653_9_gram39_leftRows.map Grid.ofRows
private theorem box36653_9_gram39_left_eq : splitChild? row36653Orientation.signs box36653_9_gram39_run0 0 0 0 8 (47626367285479) false = box36653_9_gram39_left := by decide +kernel

private def box36653_9_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram39_run0 0 0 0 8 (47626367285479) true).map Grid.toRows)
private def box36653_9_gram39_right : Option (Grid 11) := box36653_9_gram39_rightRows.map Grid.ofRows
private theorem box36653_9_gram39_right_eq : splitChild? row36653Orientation.signs box36653_9_gram39_run0 0 0 0 8 (47626367285479) true = box36653_9_gram39_right := by decide +kernel

private def box36653_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram39_left.bind (run row36653Orientation.signs 8 0x83a5a3656532a68053203210a085315253a8a365a065a6856580652060856520608565206085a0526532603253203210a285a083318082508150))).map Grid.toRows)
private def box36653_9_gram40_run0 : Option (Grid 11) := box36653_9_gram40_run0Rows.map Grid.ofRows
private theorem box36653_9_gram40_run0_eq : (box36653_9_gram39_left.bind (run row36653Orientation.signs 8 0x83a5a3656532a68053203210a085315253a8a365a065a6856580652060856520608565206085a0526532603253203210a285a083318082508150)) = box36653_9_gram40_run0 := by decide +kernel

private def box36653_9_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram40_run0.bind (run row36653Orientation.signs 8 0x83a5a3656532a68053203210a085315253a8a365a065a6856580652060856520608565206085a0526532))).map Grid.toRows)
private def box36653_9_gram40_run8 : Option (Grid 11) := box36653_9_gram40_run8Rows.map Grid.ofRows
private theorem box36653_9_gram40_run8_eq : (box36653_9_gram40_run0.bind (run row36653Orientation.signs 8 0x83a5a3656532a68053203210a085315253a8a365a065a6856580652060856520608565206085a0526532)) = box36653_9_gram40_run8 := by decide +kernel

private def box36653_9_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram40_run8.bind (run row36653Orientation.signs 8 0x83a5a3656532a68053203210a085315253a8a365a065a6856580))).map Grid.toRows)
private def box36653_9_gram40_run16 : Option (Grid 11) := box36653_9_gram40_run16Rows.map Grid.ofRows
private theorem box36653_9_gram40_run16_eq : (box36653_9_gram40_run8.bind (run row36653Orientation.signs 8 0x83a5a3656532a68053203210a085315253a8a365a065a6856580)) = box36653_9_gram40_run16 := by decide +kernel

private def box36653_9_gram40_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram40_run16.bind (run row36653Orientation.signs 5 0x83a5a3656532a6805320))).map Grid.toRows)
private def box36653_9_gram40_run24 : Option (Grid 11) := box36653_9_gram40_run24Rows.map Grid.ofRows
private theorem box36653_9_gram40_run24_eq : (box36653_9_gram40_run16.bind (run row36653Orientation.signs 5 0x83a5a3656532a6805320)) = box36653_9_gram40_run24 := by decide +kernel

private theorem box36653_9_gram40_run : box36653_9_gram39_left.bind (run row36653Orientation.signs 29 0x83a5a3656532a68053203210a085315253a8a365a065a6856580652060856520608565206085a0526532603253203210a285a083318082508150) = box36653_9_gram40_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x83a5a3656532a68053203210a085315253a8a365a065a6856580652060856520608565206085a0526532603253203210a285a083318082508150 box36653_9_gram40_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x83a5a3656532a68053203210a085315253a8a365a065a6856580652060856520608565206085a0526532 box36653_9_gram40_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x83a5a3656532a68053203210a085315253a8a365a065a6856580 box36653_9_gram40_run16_eq (box36653_9_gram40_run24_eq)))

def box36653_9_gram40 : Tree 11 := .close 29 0x83a5a3656532a68053203210a085315253a8a365a065a6856580652060856520608565206085a0526532603253203210a285a083318082508150
private theorem box36653_9_gram40_checked : box36653_9_gram40.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram39_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram40_run (by decide +kernel)

private theorem box36653_9_gram41_run : box36653_9_gram39_right.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram39_right :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram39_right

private def box36653_9_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram39_right 0 0 0 5 (72774703502950) false).map Grid.toRows)
private def box36653_9_gram41_left : Option (Grid 11) := box36653_9_gram41_leftRows.map Grid.ofRows
private theorem box36653_9_gram41_left_eq : splitChild? row36653Orientation.signs box36653_9_gram39_right 0 0 0 5 (72774703502950) false = box36653_9_gram41_left := by decide +kernel

private def box36653_9_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram39_right 0 0 0 5 (72774703502950) true).map Grid.toRows)
private def box36653_9_gram41_right : Option (Grid 11) := box36653_9_gram41_rightRows.map Grid.ofRows
private theorem box36653_9_gram41_right_eq : splitChild? row36653Orientation.signs box36653_9_gram39_right 0 0 0 5 (72774703502950) true = box36653_9_gram41_right := by decide +kernel

private def box36653_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram41_left.bind (run row36653Orientation.signs 8 0x8053a052538053203210a28531203180825081502150))).map Grid.toRows)
private def box36653_9_gram42_run0 : Option (Grid 11) := box36653_9_gram42_run0Rows.map Grid.ofRows
private theorem box36653_9_gram42_run0_eq : (box36653_9_gram41_left.bind (run row36653Orientation.signs 8 0x8053a052538053203210a28531203180825081502150)) = box36653_9_gram42_run0 := by decide +kernel

private def box36653_9_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram42_run0.bind (run row36653Orientation.signs 3 0x8053a0525380))).map Grid.toRows)
private def box36653_9_gram42_run8 : Option (Grid 11) := box36653_9_gram42_run8Rows.map Grid.ofRows
private theorem box36653_9_gram42_run8_eq : (box36653_9_gram42_run0.bind (run row36653Orientation.signs 3 0x8053a0525380)) = box36653_9_gram42_run8 := by decide +kernel

private theorem box36653_9_gram42_run : box36653_9_gram41_left.bind (run row36653Orientation.signs 11 0x8053a052538053203210a28531203180825081502150) = box36653_9_gram42_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x8053a052538053203210a28531203180825081502150 box36653_9_gram42_run0_eq (box36653_9_gram42_run8_eq)

private def box36653_9_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram42_run8 0 0 5 8 (-72774703502951) false).map Grid.toRows)
private def box36653_9_gram42_left : Option (Grid 11) := box36653_9_gram42_leftRows.map Grid.ofRows
private theorem box36653_9_gram42_left_eq : splitChild? row36653Orientation.signs box36653_9_gram42_run8 0 0 5 8 (-72774703502951) false = box36653_9_gram42_left := by decide +kernel

private def box36653_9_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram42_run8 0 0 5 8 (-72774703502951) true).map Grid.toRows)
private def box36653_9_gram42_right : Option (Grid 11) := box36653_9_gram42_rightRows.map Grid.ofRows
private theorem box36653_9_gram42_right_eq : splitChild? row36653Orientation.signs box36653_9_gram42_run8 0 0 5 8 (-72774703502951) true = box36653_9_gram42_right := by decide +kernel

private def box36653_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram42_left.bind (run row36653Orientation.signs 5 0x80a5a085a08350838053))).map Grid.toRows)
private def box36653_9_gram43_run0 : Option (Grid 11) := box36653_9_gram43_run0Rows.map Grid.ofRows
private theorem box36653_9_gram43_run0_eq : (box36653_9_gram42_left.bind (run row36653Orientation.signs 5 0x80a5a085a08350838053)) = box36653_9_gram43_run0 := by decide +kernel

private theorem box36653_9_gram43_run : box36653_9_gram42_left.bind (run row36653Orientation.signs 5 0x80a5a085a08350838053) = box36653_9_gram43_run0 :=
  box36653_9_gram43_run0_eq

def box36653_9_gram43 : Tree 11 := .close 5 0x80a5a085a08350838053
private theorem box36653_9_gram43_checked : box36653_9_gram43.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram42_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram43_run (by decide +kernel)

private def box36653_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram42_right.bind (run row36653Orientation.signs 3 0x53a8a3855380))).map Grid.toRows)
private def box36653_9_gram44_run0 : Option (Grid 11) := box36653_9_gram44_run0Rows.map Grid.ofRows
private theorem box36653_9_gram44_run0_eq : (box36653_9_gram42_right.bind (run row36653Orientation.signs 3 0x53a8a3855380)) = box36653_9_gram44_run0 := by decide +kernel

private theorem box36653_9_gram44_run : box36653_9_gram42_right.bind (run row36653Orientation.signs 3 0x53a8a3855380) = box36653_9_gram44_run0 :=
  box36653_9_gram44_run0_eq

def box36653_9_gram44 : Tree 11 := .close 3 0x53a8a3855380
private theorem box36653_9_gram44_checked : box36653_9_gram44.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram42_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram44_run (by decide +kernel)

def box36653_9_gram42 : Tree 11 := .split 11 0x8053a052538053203210a28531203180825081502150 5 8 (-72774703502951) box36653_9_gram43 box36653_9_gram44
private theorem box36653_9_gram42_checked : box36653_9_gram42.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram41_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram42_run box36653_9_gram42_left_eq box36653_9_gram42_right_eq box36653_9_gram43_checked box36653_9_gram44_checked

private def box36653_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram41_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_9_gram45_run0 : Option (Grid 11) := box36653_9_gram45_run0Rows.map Grid.ofRows
private theorem box36653_9_gram45_run0_eq : (box36653_9_gram41_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_9_gram45_run0 := by decide +kernel

private theorem box36653_9_gram45_run : box36653_9_gram41_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_9_gram45_run0 :=
  box36653_9_gram45_run0_eq

private def box36653_9_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram45_run0 0 0 0 8 (72774703502950) false).map Grid.toRows)
private def box36653_9_gram45_left : Option (Grid 11) := box36653_9_gram45_leftRows.map Grid.ofRows
private theorem box36653_9_gram45_left_eq : splitChild? row36653Orientation.signs box36653_9_gram45_run0 0 0 0 8 (72774703502950) false = box36653_9_gram45_left := by decide +kernel

private def box36653_9_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram45_run0 0 0 0 8 (72774703502950) true).map Grid.toRows)
private def box36653_9_gram45_right : Option (Grid 11) := box36653_9_gram45_rightRows.map Grid.ofRows
private theorem box36653_9_gram45_right_eq : splitChild? row36653Orientation.signs box36653_9_gram45_run0 0 0 0 8 (72774703502950) true = box36653_9_gram45_right := by decide +kernel

private def box36653_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram45_left.bind (run row36653Orientation.signs 8 0xa083a340a386a685a085a05265324051548043803210a285a0834081318082508150))).map Grid.toRows)
private def box36653_9_gram46_run0 : Option (Grid 11) := box36653_9_gram46_run0Rows.map Grid.ofRows
private theorem box36653_9_gram46_run0_eq : (box36653_9_gram45_left.bind (run row36653Orientation.signs 8 0xa083a340a386a685a085a05265324051548043803210a285a0834081318082508150)) = box36653_9_gram46_run0 := by decide +kernel

private def box36653_9_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram46_run0.bind (run row36653Orientation.signs 8 0xa083a340a386a685a085a052653240515480))).map Grid.toRows)
private def box36653_9_gram46_run8 : Option (Grid 11) := box36653_9_gram46_run8Rows.map Grid.ofRows
private theorem box36653_9_gram46_run8_eq : (box36653_9_gram46_run0.bind (run row36653Orientation.signs 8 0xa083a340a386a685a085a052653240515480)) = box36653_9_gram46_run8 := by decide +kernel

private def box36653_9_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram46_run8.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_9_gram46_run16 : Option (Grid 11) := box36653_9_gram46_run16Rows.map Grid.ofRows
private theorem box36653_9_gram46_run16_eq : (box36653_9_gram46_run8.bind (run row36653Orientation.signs 1 0xa083)) = box36653_9_gram46_run16 := by decide +kernel

private theorem box36653_9_gram46_run : box36653_9_gram45_left.bind (run row36653Orientation.signs 17 0xa083a340a386a685a085a05265324051548043803210a285a0834081318082508150) = box36653_9_gram46_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0xa083a340a386a685a085a05265324051548043803210a285a0834081318082508150 box36653_9_gram46_run0_eq (run_from_eq row36653Orientation.signs 8 1 0xa083a340a386a685a085a052653240515480 box36653_9_gram46_run8_eq (box36653_9_gram46_run16_eq))

def box36653_9_gram46 : Tree 11 := .close 17 0xa083a340a386a685a085a05265324051548043803210a285a0834081318082508150
private theorem box36653_9_gram46_checked : box36653_9_gram46.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram45_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram46_run (by decide +kernel)

private def box36653_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram45_right.bind (run row36653Orientation.signs 8 0x80a5a085a054a083a052a3424051548043804286a285425140515480821032104081318082508150))).map Grid.toRows)
private def box36653_9_gram47_run0 : Option (Grid 11) := box36653_9_gram47_run0Rows.map Grid.ofRows
private theorem box36653_9_gram47_run0_eq : (box36653_9_gram45_right.bind (run row36653Orientation.signs 8 0x80a5a085a054a083a052a3424051548043804286a285425140515480821032104081318082508150)) = box36653_9_gram47_run0 := by decide +kernel

private def box36653_9_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram47_run0.bind (run row36653Orientation.signs 8 0x80a5a085a054a083a052a3424051548043804286a2854251))).map Grid.toRows)
private def box36653_9_gram47_run8 : Option (Grid 11) := box36653_9_gram47_run8Rows.map Grid.ofRows
private theorem box36653_9_gram47_run8_eq : (box36653_9_gram47_run0.bind (run row36653Orientation.signs 8 0x80a5a085a054a083a052a3424051548043804286a2854251)) = box36653_9_gram47_run8 := by decide +kernel

private def box36653_9_gram47_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram47_run8.bind (run row36653Orientation.signs 4 0x80a5a085a054a083))).map Grid.toRows)
private def box36653_9_gram47_run16 : Option (Grid 11) := box36653_9_gram47_run16Rows.map Grid.ofRows
private theorem box36653_9_gram47_run16_eq : (box36653_9_gram47_run8.bind (run row36653Orientation.signs 4 0x80a5a085a054a083)) = box36653_9_gram47_run16 := by decide +kernel

private theorem box36653_9_gram47_run : box36653_9_gram45_right.bind (run row36653Orientation.signs 20 0x80a5a085a054a083a052a3424051548043804286a285425140515480821032104081318082508150) = box36653_9_gram47_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x80a5a085a054a083a052a3424051548043804286a285425140515480821032104081318082508150 box36653_9_gram47_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x80a5a085a054a083a052a3424051548043804286a2854251 box36653_9_gram47_run8_eq (box36653_9_gram47_run16_eq))

def box36653_9_gram47 : Tree 11 := .close 20 0x80a5a085a054a083a052a3424051548043804286a285425140515480821032104081318082508150
private theorem box36653_9_gram47_checked : box36653_9_gram47.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram45_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram47_run (by decide +kernel)

def box36653_9_gram45 : Tree 11 := .split 2 0x40512150 0 8 (72774703502950) box36653_9_gram46 box36653_9_gram47
private theorem box36653_9_gram45_checked : box36653_9_gram45.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram41_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram45_run box36653_9_gram45_left_eq box36653_9_gram45_right_eq box36653_9_gram46_checked box36653_9_gram47_checked

def box36653_9_gram41 : Tree 11 := .split 0 0x0 0 5 (72774703502950) box36653_9_gram42 box36653_9_gram45
private theorem box36653_9_gram41_checked : box36653_9_gram41.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram39_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram41_run box36653_9_gram41_left_eq box36653_9_gram41_right_eq box36653_9_gram42_checked box36653_9_gram45_checked

def box36653_9_gram39 : Tree 11 := .split 2 0x31202150 0 8 (47626367285479) box36653_9_gram40 box36653_9_gram41
private theorem box36653_9_gram39_checked : box36653_9_gram39.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram35_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram39_run box36653_9_gram39_left_eq box36653_9_gram39_right_eq box36653_9_gram40_checked box36653_9_gram41_checked

def box36653_9_gram35 : Tree 11 := .split 1 0x53a8 0 5 (47626367285479) box36653_9_gram36 box36653_9_gram39
private theorem box36653_9_gram35_checked : box36653_9_gram35.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram34_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram35_run box36653_9_gram35_left_eq box36653_9_gram35_right_eq box36653_9_gram36_checked box36653_9_gram39_checked

private def box36653_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram34_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_9_gram48_run0 : Option (Grid 11) := box36653_9_gram48_run0Rows.map Grid.ofRows
private theorem box36653_9_gram48_run0_eq : (box36653_9_gram34_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_9_gram48_run0 := by decide +kernel

private theorem box36653_9_gram48_run : box36653_9_gram34_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_9_gram48_run0 :=
  box36653_9_gram48_run0_eq

private def box36653_9_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram48_run0 0 0 0 5 (47626367285479) false).map Grid.toRows)
private def box36653_9_gram48_left : Option (Grid 11) := box36653_9_gram48_leftRows.map Grid.ofRows
private theorem box36653_9_gram48_left_eq : splitChild? row36653Orientation.signs box36653_9_gram48_run0 0 0 0 5 (47626367285479) false = box36653_9_gram48_left := by decide +kernel

private def box36653_9_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram48_run0 0 0 0 5 (47626367285479) true).map Grid.toRows)
private def box36653_9_gram48_right : Option (Grid 11) := box36653_9_gram48_rightRows.map Grid.ofRows
private theorem box36653_9_gram48_right_eq : splitChild? row36653Orientation.signs box36653_9_gram48_run0 0 0 0 5 (47626367285479) true = box36653_9_gram48_right := by decide +kernel

private def box36653_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram48_left.bind (run row36653Orientation.signs 8 0x408554a1405154a0a450a08354a140a1a361a051a1508065a083a361a051405165206120312080656053a152603254a1a251536032606520a2856053a1526032a251502153603260825021506520a2856053a1526032a2515021536032608250215065206053a1526032a2513260652053206053a15232606520a28560536582605260325021825021506520658250218250215053205021215050212150))).map Grid.toRows)
private def box36653_9_gram49_run0 : Option (Grid 11) := box36653_9_gram49_run0Rows.map Grid.ofRows
private theorem box36653_9_gram49_run0_eq : (box36653_9_gram48_left.bind (run row36653Orientation.signs 8 0x408554a1405154a0a450a08354a140a1a361a051a1508065a083a361a051405165206120312080656053a152603254a1a251536032606520a2856053a1526032a251502153603260825021506520a2856053a1526032a2515021536032608250215065206053a1526032a2513260652053206053a15232606520a28560536582605260325021825021506520658250218250215053205021215050212150)) = box36653_9_gram49_run0 := by decide +kernel

private def box36653_9_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram49_run0.bind (run row36653Orientation.signs 8 0x408554a1405154a0a450a08354a140a1a361a051a1508065a083a361a051405165206120312080656053a152603254a1a251536032606520a2856053a1526032a251502153603260825021506520a2856053a1526032a2515021536032608250215065206053a1526032a2513260652053206053a15232606520a285605365826052603250218250215065206582))).map Grid.toRows)
private def box36653_9_gram49_run8 : Option (Grid 11) := box36653_9_gram49_run8Rows.map Grid.ofRows
private theorem box36653_9_gram49_run8_eq : (box36653_9_gram49_run0.bind (run row36653Orientation.signs 8 0x408554a1405154a0a450a08354a140a1a361a051a1508065a083a361a051405165206120312080656053a152603254a1a251536032606520a2856053a1526032a251502153603260825021506520a2856053a1526032a2515021536032608250215065206053a1526032a2513260652053206053a15232606520a285605365826052603250218250215065206582)) = box36653_9_gram49_run8 := by decide +kernel

private def box36653_9_gram49_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram49_run8.bind (run row36653Orientation.signs 8 0x408554a1405154a0a450a08354a140a1a361a051a1508065a083a361a051405165206120312080656053a152603254a1a251536032606520a2856053a1526032a251502153603260825021506520a2856053a1526032a2515021536032608250215065206053a1526032a2513260652053206053a15232606520a2856053))).map Grid.toRows)
private def box36653_9_gram49_run16 : Option (Grid 11) := box36653_9_gram49_run16Rows.map Grid.ofRows
private theorem box36653_9_gram49_run16_eq : (box36653_9_gram49_run8.bind (run row36653Orientation.signs 8 0x408554a1405154a0a450a08354a140a1a361a051a1508065a083a361a051405165206120312080656053a152603254a1a251536032606520a2856053a1526032a251502153603260825021506520a2856053a1526032a2515021536032608250215065206053a1526032a2513260652053206053a15232606520a2856053)) = box36653_9_gram49_run16 := by decide +kernel

private def box36653_9_gram49_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram49_run16.bind (run row36653Orientation.signs 8 0x408554a1405154a0a450a08354a140a1a361a051a1508065a083a361a051405165206120312080656053a152603254a1a251536032606520a2856053a1526032a251502153603260825021506520a2856053a1526032a2515021536032608250215065206053a1526032a2513260))).map Grid.toRows)
private def box36653_9_gram49_run24 : Option (Grid 11) := box36653_9_gram49_run24Rows.map Grid.ofRows
private theorem box36653_9_gram49_run24_eq : (box36653_9_gram49_run16.bind (run row36653Orientation.signs 8 0x408554a1405154a0a450a08354a140a1a361a051a1508065a083a361a051405165206120312080656053a152603254a1a251536032606520a2856053a1526032a251502153603260825021506520a2856053a1526032a2515021536032608250215065206053a1526032a2513260)) = box36653_9_gram49_run24 := by decide +kernel

private def box36653_9_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram49_run24.bind (run row36653Orientation.signs 8 0x408554a1405154a0a450a08354a140a1a361a051a1508065a083a361a051405165206120312080656053a152603254a1a251536032606520a2856053a1526032a251502153603260825021506520a2856053a1526032a251502153603260))).map Grid.toRows)
private def box36653_9_gram49_run32 : Option (Grid 11) := box36653_9_gram49_run32Rows.map Grid.ofRows
private theorem box36653_9_gram49_run32_eq : (box36653_9_gram49_run24.bind (run row36653Orientation.signs 8 0x408554a1405154a0a450a08354a140a1a361a051a1508065a083a361a051405165206120312080656053a152603254a1a251536032606520a2856053a1526032a251502153603260825021506520a2856053a1526032a251502153603260)) = box36653_9_gram49_run32 := by decide +kernel

private def box36653_9_gram49_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram49_run32.bind (run row36653Orientation.signs 8 0x408554a1405154a0a450a08354a140a1a361a051a1508065a083a361a051405165206120312080656053a152603254a1a251536032606520a2856053a1526032a251502153603260825021506520))).map Grid.toRows)
private def box36653_9_gram49_run40 : Option (Grid 11) := box36653_9_gram49_run40Rows.map Grid.ofRows
private theorem box36653_9_gram49_run40_eq : (box36653_9_gram49_run32.bind (run row36653Orientation.signs 8 0x408554a1405154a0a450a08354a140a1a361a051a1508065a083a361a051405165206120312080656053a152603254a1a251536032606520a2856053a1526032a251502153603260825021506520)) = box36653_9_gram49_run40 := by decide +kernel

private def box36653_9_gram49_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram49_run40.bind (run row36653Orientation.signs 8 0x408554a1405154a0a450a08354a140a1a361a051a1508065a083a361a051405165206120312080656053a152603254a1a251536032606520a2856053a152))).map Grid.toRows)
private def box36653_9_gram49_run48 : Option (Grid 11) := box36653_9_gram49_run48Rows.map Grid.ofRows
private theorem box36653_9_gram49_run48_eq : (box36653_9_gram49_run40.bind (run row36653Orientation.signs 8 0x408554a1405154a0a450a08354a140a1a361a051a1508065a083a361a051405165206120312080656053a152603254a1a251536032606520a2856053a152)) = box36653_9_gram49_run48 := by decide +kernel

private def box36653_9_gram49_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram49_run48.bind (run row36653Orientation.signs 8 0x408554a1405154a0a450a08354a140a1a361a051a1508065a083a361a051405165206120312080656053a1526032))).map Grid.toRows)
private def box36653_9_gram49_run56 : Option (Grid 11) := box36653_9_gram49_run56Rows.map Grid.ofRows
private theorem box36653_9_gram49_run56_eq : (box36653_9_gram49_run48.bind (run row36653Orientation.signs 8 0x408554a1405154a0a450a08354a140a1a361a051a1508065a083a361a051405165206120312080656053a1526032)) = box36653_9_gram49_run56 := by decide +kernel

private def box36653_9_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram49_run56.bind (run row36653Orientation.signs 8 0x408554a1405154a0a450a08354a140a1a361a051a1508065a083a361a051))).map Grid.toRows)
private def box36653_9_gram49_run64 : Option (Grid 11) := box36653_9_gram49_run64Rows.map Grid.ofRows
private theorem box36653_9_gram49_run64_eq : (box36653_9_gram49_run56.bind (run row36653Orientation.signs 8 0x408554a1405154a0a450a08354a140a1a361a051a1508065a083a361a051)) = box36653_9_gram49_run64 := by decide +kernel

private def box36653_9_gram49_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram49_run64.bind (run row36653Orientation.signs 7 0x408554a1405154a0a450a08354a1))).map Grid.toRows)
private def box36653_9_gram49_run72 : Option (Grid 11) := box36653_9_gram49_run72Rows.map Grid.ofRows
private theorem box36653_9_gram49_run72_eq : (box36653_9_gram49_run64.bind (run row36653Orientation.signs 7 0x408554a1405154a0a450a08354a1)) = box36653_9_gram49_run72 := by decide +kernel

private theorem box36653_9_gram49_run : box36653_9_gram48_left.bind (run row36653Orientation.signs 79 0x408554a1405154a0a450a08354a140a1a361a051a1508065a083a361a051405165206120312080656053a152603254a1a251536032606520a2856053a1526032a251502153603260825021506520a2856053a1526032a2515021536032608250215065206053a1526032a2513260652053206053a15232606520a28560536582605260325021825021506520658250218250215053205021215050212150) = box36653_9_gram49_run72 :=
  run_from_eq row36653Orientation.signs 8 71 0x408554a1405154a0a450a08354a140a1a361a051a1508065a083a361a051405165206120312080656053a152603254a1a251536032606520a2856053a1526032a251502153603260825021506520a2856053a1526032a2515021536032608250215065206053a1526032a2513260652053206053a15232606520a28560536582605260325021825021506520658250218250215053205021215050212150 box36653_9_gram49_run0_eq (run_from_eq row36653Orientation.signs 8 63 0x408554a1405154a0a450a08354a140a1a361a051a1508065a083a361a051405165206120312080656053a152603254a1a251536032606520a2856053a1526032a251502153603260825021506520a2856053a1526032a2515021536032608250215065206053a1526032a2513260652053206053a15232606520a285605365826052603250218250215065206582 box36653_9_gram49_run8_eq (run_from_eq row36653Orientation.signs 8 55 0x408554a1405154a0a450a08354a140a1a361a051a1508065a083a361a051405165206120312080656053a152603254a1a251536032606520a2856053a1526032a251502153603260825021506520a2856053a1526032a2515021536032608250215065206053a1526032a2513260652053206053a15232606520a2856053 box36653_9_gram49_run16_eq (run_from_eq row36653Orientation.signs 8 47 0x408554a1405154a0a450a08354a140a1a361a051a1508065a083a361a051405165206120312080656053a152603254a1a251536032606520a2856053a1526032a251502153603260825021506520a2856053a1526032a2515021536032608250215065206053a1526032a2513260 box36653_9_gram49_run24_eq (run_from_eq row36653Orientation.signs 8 39 0x408554a1405154a0a450a08354a140a1a361a051a1508065a083a361a051405165206120312080656053a152603254a1a251536032606520a2856053a1526032a251502153603260825021506520a2856053a1526032a251502153603260 box36653_9_gram49_run32_eq (run_from_eq row36653Orientation.signs 8 31 0x408554a1405154a0a450a08354a140a1a361a051a1508065a083a361a051405165206120312080656053a152603254a1a251536032606520a2856053a1526032a251502153603260825021506520 box36653_9_gram49_run40_eq (run_from_eq row36653Orientation.signs 8 23 0x408554a1405154a0a450a08354a140a1a361a051a1508065a083a361a051405165206120312080656053a152603254a1a251536032606520a2856053a152 box36653_9_gram49_run48_eq (run_from_eq row36653Orientation.signs 8 15 0x408554a1405154a0a450a08354a140a1a361a051a1508065a083a361a051405165206120312080656053a1526032 box36653_9_gram49_run56_eq (run_from_eq row36653Orientation.signs 8 7 0x408554a1405154a0a450a08354a140a1a361a051a1508065a083a361a051 box36653_9_gram49_run64_eq (box36653_9_gram49_run72_eq)))))))))

def box36653_9_gram49 : Tree 11 := .close 79 0x408554a1405154a0a450a08354a140a1a361a051a1508065a083a361a051405165206120312080656053a152603254a1a251536032606520a2856053a1526032a251502153603260825021506520a2856053a1526032a2515021536032608250215065206053a1526032a2513260652053206053a15232606520a28560536582605260325021825021506520658250218250215053205021215050212150
private theorem box36653_9_gram49_checked : box36653_9_gram49.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram48_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram49_run (by decide +kernel)

private def box36653_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram48_right.bind (run row36653Orientation.signs 1 0x3120))).map Grid.toRows)
private def box36653_9_gram50_run0 : Option (Grid 11) := box36653_9_gram50_run0Rows.map Grid.ofRows
private theorem box36653_9_gram50_run0_eq : (box36653_9_gram48_right.bind (run row36653Orientation.signs 1 0x3120)) = box36653_9_gram50_run0 := by decide +kernel

private theorem box36653_9_gram50_run : box36653_9_gram48_right.bind (run row36653Orientation.signs 1 0x3120) = box36653_9_gram50_run0 :=
  box36653_9_gram50_run0_eq

private def box36653_9_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram50_run0 0 0 0 8 (47626367285479) false).map Grid.toRows)
private def box36653_9_gram50_left : Option (Grid 11) := box36653_9_gram50_leftRows.map Grid.ofRows
private theorem box36653_9_gram50_left_eq : splitChild? row36653Orientation.signs box36653_9_gram50_run0 0 0 0 8 (47626367285479) false = box36653_9_gram50_left := by decide +kernel

private def box36653_9_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram50_run0 0 0 0 8 (47626367285479) true).map Grid.toRows)
private def box36653_9_gram50_right : Option (Grid 11) := box36653_9_gram50_rightRows.map Grid.ofRows
private theorem box36653_9_gram50_right_eq : splitChild? row36653Orientation.signs box36653_9_gram50_run0 0 0 0 8 (47626367285479) true = box36653_9_gram50_right := by decide +kernel

private def box36653_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram50_left.bind (run row36653Orientation.signs 8 0x4086608540858065658454a164516580548085606520612050866085a1546532603240515480531032104081318081508130))).map Grid.toRows)
private def box36653_9_gram51_run0 : Option (Grid 11) := box36653_9_gram51_run0Rows.map Grid.ofRows
private theorem box36653_9_gram51_run0_eq : (box36653_9_gram50_left.bind (run row36653Orientation.signs 8 0x4086608540858065658454a164516580548085606520612050866085a1546532603240515480531032104081318081508130)) = box36653_9_gram51_run0 := by decide +kernel

private def box36653_9_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram51_run0.bind (run row36653Orientation.signs 8 0x4086608540858065658454a164516580548085606520612050866085a15465326032))).map Grid.toRows)
private def box36653_9_gram51_run8 : Option (Grid 11) := box36653_9_gram51_run8Rows.map Grid.ofRows
private theorem box36653_9_gram51_run8_eq : (box36653_9_gram51_run0.bind (run row36653Orientation.signs 8 0x4086608540858065658454a164516580548085606520612050866085a15465326032)) = box36653_9_gram51_run8 := by decide +kernel

private def box36653_9_gram51_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram51_run8.bind (run row36653Orientation.signs 8 0x4086608540858065658454a1645165805480))).map Grid.toRows)
private def box36653_9_gram51_run16 : Option (Grid 11) := box36653_9_gram51_run16Rows.map Grid.ofRows
private theorem box36653_9_gram51_run16_eq : (box36653_9_gram51_run8.bind (run row36653Orientation.signs 8 0x4086608540858065658454a1645165805480)) = box36653_9_gram51_run16 := by decide +kernel

private def box36653_9_gram51_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram51_run16.bind (run row36653Orientation.signs 1 0x4086))).map Grid.toRows)
private def box36653_9_gram51_run24 : Option (Grid 11) := box36653_9_gram51_run24Rows.map Grid.ofRows
private theorem box36653_9_gram51_run24_eq : (box36653_9_gram51_run16.bind (run row36653Orientation.signs 1 0x4086)) = box36653_9_gram51_run24 := by decide +kernel

private theorem box36653_9_gram51_run : box36653_9_gram50_left.bind (run row36653Orientation.signs 25 0x4086608540858065658454a164516580548085606520612050866085a1546532603240515480531032104081318081508130) = box36653_9_gram51_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x4086608540858065658454a164516580548085606520612050866085a1546532603240515480531032104081318081508130 box36653_9_gram51_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x4086608540858065658454a164516580548085606520612050866085a15465326032 box36653_9_gram51_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x4086608540858065658454a1645165805480 box36653_9_gram51_run16_eq (box36653_9_gram51_run24_eq)))

def box36653_9_gram51 : Tree 11 := .close 25 0x4086608540858065658454a164516580548085606520612050866085a1546532603240515480531032104081318081508130
private theorem box36653_9_gram51_checked : box36653_9_gram51.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram50_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram51_run (by decide +kernel)

private def box36653_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram50_right.bind (run row36653Orientation.signs 8 0xa054a08354a1a451405154a0a450a150a34040a5a08354a14051a3404085a154a054a08354a1405154804380a385a154a05254a14051548053805310a285a1854051548031808150))).map Grid.toRows)
private def box36653_9_gram52_run0 : Option (Grid 11) := box36653_9_gram52_run0Rows.map Grid.ofRows
private theorem box36653_9_gram52_run0_eq : (box36653_9_gram50_right.bind (run row36653Orientation.signs 8 0xa054a08354a1a451405154a0a450a150a34040a5a08354a14051a3404085a154a054a08354a1405154804380a385a154a05254a14051548053805310a285a1854051548031808150)) = box36653_9_gram52_run0 := by decide +kernel

private def box36653_9_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram52_run0.bind (run row36653Orientation.signs 8 0xa054a08354a1a451405154a0a450a150a34040a5a08354a14051a3404085a154a054a08354a1405154804380a385a154a05254a140515480))).map Grid.toRows)
private def box36653_9_gram52_run8 : Option (Grid 11) := box36653_9_gram52_run8Rows.map Grid.ofRows
private theorem box36653_9_gram52_run8_eq : (box36653_9_gram52_run0.bind (run row36653Orientation.signs 8 0xa054a08354a1a451405154a0a450a150a34040a5a08354a14051a3404085a154a054a08354a1405154804380a385a154a05254a140515480)) = box36653_9_gram52_run8 := by decide +kernel

private def box36653_9_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram52_run8.bind (run row36653Orientation.signs 8 0xa054a08354a1a451405154a0a450a150a34040a5a08354a14051a3404085a154a054a08354a14051))).map Grid.toRows)
private def box36653_9_gram52_run16 : Option (Grid 11) := box36653_9_gram52_run16Rows.map Grid.ofRows
private theorem box36653_9_gram52_run16_eq : (box36653_9_gram52_run8.bind (run row36653Orientation.signs 8 0xa054a08354a1a451405154a0a450a150a34040a5a08354a14051a3404085a154a054a08354a14051)) = box36653_9_gram52_run16 := by decide +kernel

private def box36653_9_gram52_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram52_run16.bind (run row36653Orientation.signs 8 0xa054a08354a1a451405154a0a450a150a34040a5a08354a1))).map Grid.toRows)
private def box36653_9_gram52_run24 : Option (Grid 11) := box36653_9_gram52_run24Rows.map Grid.ofRows
private theorem box36653_9_gram52_run24_eq : (box36653_9_gram52_run16.bind (run row36653Orientation.signs 8 0xa054a08354a1a451405154a0a450a150a34040a5a08354a1)) = box36653_9_gram52_run24 := by decide +kernel

private def box36653_9_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram52_run24.bind (run row36653Orientation.signs 4 0xa054a08354a1a451))).map Grid.toRows)
private def box36653_9_gram52_run32 : Option (Grid 11) := box36653_9_gram52_run32Rows.map Grid.ofRows
private theorem box36653_9_gram52_run32_eq : (box36653_9_gram52_run24.bind (run row36653Orientation.signs 4 0xa054a08354a1a451)) = box36653_9_gram52_run32 := by decide +kernel

private theorem box36653_9_gram52_run : box36653_9_gram50_right.bind (run row36653Orientation.signs 36 0xa054a08354a1a451405154a0a450a150a34040a5a08354a14051a3404085a154a054a08354a1405154804380a385a154a05254a14051548053805310a285a1854051548031808150) = box36653_9_gram52_run32 :=
  run_from_eq row36653Orientation.signs 8 28 0xa054a08354a1a451405154a0a450a150a34040a5a08354a14051a3404085a154a054a08354a1405154804380a385a154a05254a14051548053805310a285a1854051548031808150 box36653_9_gram52_run0_eq (run_from_eq row36653Orientation.signs 8 20 0xa054a08354a1a451405154a0a450a150a34040a5a08354a14051a3404085a154a054a08354a1405154804380a385a154a05254a140515480 box36653_9_gram52_run8_eq (run_from_eq row36653Orientation.signs 8 12 0xa054a08354a1a451405154a0a450a150a34040a5a08354a14051a3404085a154a054a08354a14051 box36653_9_gram52_run16_eq (run_from_eq row36653Orientation.signs 8 4 0xa054a08354a1a451405154a0a450a150a34040a5a08354a1 box36653_9_gram52_run24_eq (box36653_9_gram52_run32_eq))))

def box36653_9_gram52 : Tree 11 := .close 36 0xa054a08354a1a451405154a0a450a150a34040a5a08354a14051a3404085a154a054a08354a1405154804380a385a154a05254a14051548053805310a285a1854051548031808150
private theorem box36653_9_gram52_checked : box36653_9_gram52.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram50_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram52_run (by decide +kernel)

def box36653_9_gram50 : Tree 11 := .split 1 0x3120 0 8 (47626367285479) box36653_9_gram51 box36653_9_gram52
private theorem box36653_9_gram50_checked : box36653_9_gram50.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram48_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram50_run box36653_9_gram50_left_eq box36653_9_gram50_right_eq box36653_9_gram51_checked box36653_9_gram52_checked

def box36653_9_gram48 : Tree 11 := .split 1 0x53a8 0 5 (47626367285479) box36653_9_gram49 box36653_9_gram50
private theorem box36653_9_gram48_checked : box36653_9_gram48.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram34_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram48_run box36653_9_gram48_left_eq box36653_9_gram48_right_eq box36653_9_gram49_checked box36653_9_gram50_checked

def box36653_9_gram34 : Tree 11 := .split 0 0x0 5 8 (-47626367285480) box36653_9_gram35 box36653_9_gram48
private theorem box36653_9_gram34_checked : box36653_9_gram34.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram34_run box36653_9_gram34_left_eq box36653_9_gram34_right_eq box36653_9_gram35_checked box36653_9_gram48_checked

def box36653_9_gram2 : Tree 11 := .split 0 0x0 5 8 (-97923039720422) box36653_9_gram3 box36653_9_gram34
theorem box36653_9_gram2_checked : box36653_9_gram2.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram2_run box36653_9_gram2_left_eq box36653_9_gram2_right_eq box36653_9_gram3_checked box36653_9_gram34_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
