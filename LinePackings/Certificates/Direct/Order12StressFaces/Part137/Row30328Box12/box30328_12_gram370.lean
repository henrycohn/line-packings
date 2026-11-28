module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.Bounds

/-! # Gram checks for row 30328 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_12_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram300_right.bind (run row30328Orientation.signs 6 0x72a6a6b7ba7575a665b765a7))).map Grid.toRows)
private def box30328_12_gram370_run0 : Option (Grid 12) := box30328_12_gram370_run0Rows.map Grid.ofRows
private theorem box30328_12_gram370_run0_eq : (box30328_12_gram300_right.bind (run row30328Orientation.signs 6 0x72a6a6b7ba7575a665b765a7)) = box30328_12_gram370_run0 := by decide +kernel

private theorem box30328_12_gram370_run : box30328_12_gram300_right.bind (run row30328Orientation.signs 6 0x72a6a6b7ba7575a665b765a7) = box30328_12_gram370_run0 :=
  box30328_12_gram370_run0_eq

private def box30328_12_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram370_run0 0 0 0 5 (159657939421676) false).map Grid.toRows)
private def box30328_12_gram370_left : Option (Grid 12) := box30328_12_gram370_leftRows.map Grid.ofRows
private theorem box30328_12_gram370_left_eq : splitChild? row30328Orientation.signs box30328_12_gram370_run0 0 0 0 5 (159657939421676) false = box30328_12_gram370_left := by decide +kernel

private def box30328_12_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram370_run0 0 0 0 5 (159657939421676) true).map Grid.toRows)
private def box30328_12_gram370_right : Option (Grid 12) := box30328_12_gram370_rightRows.map Grid.ofRows
private theorem box30328_12_gram370_right_eq : splitChild? row30328Orientation.signs box30328_12_gram370_run0 0 0 0 5 (159657939421676) true = box30328_12_gram370_right := by decide +kernel

private theorem box30328_12_gram371_run : box30328_12_gram370_left.bind (run row30328Orientation.signs 0 0x0) = box30328_12_gram370_left :=
  run_from_zero row30328Orientation.signs 0 box30328_12_gram370_left

private def box30328_12_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram370_left 0 0 0 7 (159657939421676) false).map Grid.toRows)
private def box30328_12_gram371_left : Option (Grid 12) := box30328_12_gram371_leftRows.map Grid.ofRows
private theorem box30328_12_gram371_left_eq : splitChild? row30328Orientation.signs box30328_12_gram370_left 0 0 0 7 (159657939421676) false = box30328_12_gram371_left := by decide +kernel

private def box30328_12_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram370_left 0 0 0 7 (159657939421676) true).map Grid.toRows)
private def box30328_12_gram371_right : Option (Grid 12) := box30328_12_gram371_rightRows.map Grid.ofRows
private theorem box30328_12_gram371_right_eq : splitChild? row30328Orientation.signs box30328_12_gram370_left 0 0 0 7 (159657939421676) true = box30328_12_gram371_right := by decide +kernel

private theorem box30328_12_gram372_run : box30328_12_gram371_left.bind (run row30328Orientation.signs 0 0x0) = box30328_12_gram371_left :=
  run_from_zero row30328Orientation.signs 0 box30328_12_gram371_left

private def box30328_12_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram371_left 0 0 5 7 (-77689531302234) false).map Grid.toRows)
private def box30328_12_gram372_left : Option (Grid 12) := box30328_12_gram372_leftRows.map Grid.ofRows
private theorem box30328_12_gram372_left_eq : splitChild? row30328Orientation.signs box30328_12_gram371_left 0 0 5 7 (-77689531302234) false = box30328_12_gram372_left := by decide +kernel

private def box30328_12_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram371_left 0 0 5 7 (-77689531302234) true).map Grid.toRows)
private def box30328_12_gram372_right : Option (Grid 12) := box30328_12_gram372_rightRows.map Grid.ofRows
private theorem box30328_12_gram372_right_eq : splitChild? row30328Orientation.signs box30328_12_gram371_left 0 0 5 7 (-77689531302234) true = box30328_12_gram372_right := by decide +kernel

private def box30328_12_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram372_left.bind (run row30328Orientation.signs 8 0x8073605265b7b3a7b2a687b5a6b5ba75))).map Grid.toRows)
private def box30328_12_gram373_run0 : Option (Grid 12) := box30328_12_gram373_run0Rows.map Grid.ofRows
private theorem box30328_12_gram373_run0_eq : (box30328_12_gram372_left.bind (run row30328Orientation.signs 8 0x8073605265b7b3a7b2a687b5a6b5ba75)) = box30328_12_gram373_run0 := by decide +kernel

private theorem box30328_12_gram373_run : box30328_12_gram372_left.bind (run row30328Orientation.signs 8 0x8073605265b7b3a7b2a687b5a6b5ba75) = box30328_12_gram373_run0 :=
  box30328_12_gram373_run0_eq

private def box30328_12_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram373_run0 0 0 0 5 (136392300865726) false).map Grid.toRows)
private def box30328_12_gram373_left : Option (Grid 12) := box30328_12_gram373_leftRows.map Grid.ofRows
private theorem box30328_12_gram373_left_eq : splitChild? row30328Orientation.signs box30328_12_gram373_run0 0 0 0 5 (136392300865726) false = box30328_12_gram373_left := by decide +kernel

private def box30328_12_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram373_run0 0 0 0 5 (136392300865726) true).map Grid.toRows)
private def box30328_12_gram373_right : Option (Grid 12) := box30328_12_gram373_rightRows.map Grid.ofRows
private theorem box30328_12_gram373_right_eq : splitChild? row30328Orientation.signs box30328_12_gram373_run0 0 0 0 5 (136392300865726) true = box30328_12_gram373_right := by decide +kernel

private def box30328_12_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram373_left.bind (run row30328Orientation.signs 15 0x763063b8b387873080528250821080528230321082b63180865081502150))).map Grid.toRows)
private def box30328_12_gram374_run0 : Option (Grid 12) := box30328_12_gram374_run0Rows.map Grid.ofRows
private theorem box30328_12_gram374_run0_eq : (box30328_12_gram373_left.bind (run row30328Orientation.signs 15 0x763063b8b387873080528250821080528230321082b63180865081502150)) = box30328_12_gram374_run0 := by decide +kernel

private theorem box30328_12_gram374_run : box30328_12_gram373_left.bind (run row30328Orientation.signs 15 0x763063b8b387873080528250821080528230321082b63180865081502150) = box30328_12_gram374_run0 :=
  box30328_12_gram374_run0_eq

def box30328_12_gram374 : Tree 12 := .close 15 0x763063b8b387873080528250821080528230321082b63180865081502150
private theorem box30328_12_gram374_checked : box30328_12_gram374.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram373_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram374_run (by decide +kernel)

private def box30328_12_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram373_right.bind (run row30328Orientation.signs 16 0xb87387608730708380528250821082b680528650821082b66052865081502150))).map Grid.toRows)
private def box30328_12_gram375_run0 : Option (Grid 12) := box30328_12_gram375_run0Rows.map Grid.ofRows
private theorem box30328_12_gram375_run0_eq : (box30328_12_gram373_right.bind (run row30328Orientation.signs 16 0xb87387608730708380528250821082b680528650821082b66052865081502150)) = box30328_12_gram375_run0 := by decide +kernel

private theorem box30328_12_gram375_run : box30328_12_gram373_right.bind (run row30328Orientation.signs 16 0xb87387608730708380528250821082b680528650821082b66052865081502150) = box30328_12_gram375_run0 :=
  box30328_12_gram375_run0_eq

def box30328_12_gram375 : Tree 12 := .close 16 0xb87387608730708380528250821082b680528650821082b66052865081502150
private theorem box30328_12_gram375_checked : box30328_12_gram375.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram373_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram375_run (by decide +kernel)

def box30328_12_gram373 : Tree 12 := .split 8 0x8073605265b7b3a7b2a687b5a6b5ba75 0 5 (136392300865726) box30328_12_gram374 box30328_12_gram375
private theorem box30328_12_gram373_checked : box30328_12_gram373.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram372_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram373_run box30328_12_gram373_left_eq box30328_12_gram373_right_eq box30328_12_gram374_checked box30328_12_gram375_checked

private def box30328_12_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram372_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_12_gram376_run0 : Option (Grid 12) := box30328_12_gram376_run0Rows.map Grid.ofRows
private theorem box30328_12_gram376_run0_eq : (box30328_12_gram372_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_12_gram376_run0 := by decide +kernel

private theorem box30328_12_gram376_run : box30328_12_gram372_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_12_gram376_run0 :=
  box30328_12_gram376_run0_eq

def box30328_12_gram376 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_12_gram376_checked : box30328_12_gram376.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram372_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram376_run (by decide +kernel)

def box30328_12_gram372 : Tree 12 := .split 0 0x0 5 7 (-77689531302234) box30328_12_gram373 box30328_12_gram376
private theorem box30328_12_gram372_checked : box30328_12_gram372.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram371_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram372_run box30328_12_gram372_left_eq box30328_12_gram372_right_eq box30328_12_gram373_checked box30328_12_gram376_checked

private def box30328_12_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram371_right.bind (run row30328Orientation.signs 11 0xa23032a7a073a372a32072a6a073a672a37232707230))).map Grid.toRows)
private def box30328_12_gram377_run0 : Option (Grid 12) := box30328_12_gram377_run0Rows.map Grid.ofRows
private theorem box30328_12_gram377_run0_eq : (box30328_12_gram371_right.bind (run row30328Orientation.signs 11 0xa23032a7a073a372a32072a6a073a672a37232707230)) = box30328_12_gram377_run0 := by decide +kernel

private theorem box30328_12_gram377_run : box30328_12_gram371_right.bind (run row30328Orientation.signs 11 0xa23032a7a073a372a32072a6a073a672a37232707230) = box30328_12_gram377_run0 :=
  box30328_12_gram377_run0_eq

def box30328_12_gram377 : Tree 12 := .close 11 0xa23032a7a073a372a32072a6a073a672a37232707230
private theorem box30328_12_gram377_checked : box30328_12_gram377.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram371_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram377_run (by decide +kernel)

def box30328_12_gram371 : Tree 12 := .split 0 0x0 0 7 (159657939421676) box30328_12_gram372 box30328_12_gram377
private theorem box30328_12_gram371_checked : box30328_12_gram371.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram370_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram371_run box30328_12_gram371_left_eq box30328_12_gram371_right_eq box30328_12_gram372_checked box30328_12_gram377_checked

private def box30328_12_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram370_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30328_12_gram378_run0 : Option (Grid 12) := box30328_12_gram378_run0Rows.map Grid.ofRows
private theorem box30328_12_gram378_run0_eq : (box30328_12_gram370_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_12_gram378_run0 := by decide +kernel

private theorem box30328_12_gram378_run : box30328_12_gram370_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_12_gram378_run0 :=
  box30328_12_gram378_run0_eq

private def box30328_12_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram378_run0 0 0 0 7 (159657939421676) false).map Grid.toRows)
private def box30328_12_gram378_left : Option (Grid 12) := box30328_12_gram378_leftRows.map Grid.ofRows
private theorem box30328_12_gram378_left_eq : splitChild? row30328Orientation.signs box30328_12_gram378_run0 0 0 0 7 (159657939421676) false = box30328_12_gram378_left := by decide +kernel

private def box30328_12_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram378_run0 0 0 0 7 (159657939421676) true).map Grid.toRows)
private def box30328_12_gram378_right : Option (Grid 12) := box30328_12_gram378_rightRows.map Grid.ofRows
private theorem box30328_12_gram378_right_eq : splitChild? row30328Orientation.signs box30328_12_gram378_run0 0 0 0 7 (159657939421676) true = box30328_12_gram378_right := by decide +kernel

private theorem box30328_12_gram379_run : box30328_12_gram378_left.bind (run row30328Orientation.signs 0 0x0) = box30328_12_gram378_left :=
  run_from_zero row30328Orientation.signs 0 box30328_12_gram378_left

private def box30328_12_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram378_left 0 0 5 7 (-77689531302234) false).map Grid.toRows)
private def box30328_12_gram379_left : Option (Grid 12) := box30328_12_gram379_leftRows.map Grid.ofRows
private theorem box30328_12_gram379_left_eq : splitChild? row30328Orientation.signs box30328_12_gram378_left 0 0 5 7 (-77689531302234) false = box30328_12_gram379_left := by decide +kernel

private def box30328_12_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram378_left 0 0 5 7 (-77689531302234) true).map Grid.toRows)
private def box30328_12_gram379_right : Option (Grid 12) := box30328_12_gram379_rightRows.map Grid.ofRows
private theorem box30328_12_gram379_right_eq : splitChild? row30328Orientation.signs box30328_12_gram378_left 0 0 5 7 (-77689531302234) true = box30328_12_gram379_right := by decide +kernel

private def box30328_12_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram379_left.bind (run row30328Orientation.signs 8 0x807365b7b3a7b2a672a687b5a6b5ba75))).map Grid.toRows)
private def box30328_12_gram380_run0 : Option (Grid 12) := box30328_12_gram380_run0Rows.map Grid.ofRows
private theorem box30328_12_gram380_run0_eq : (box30328_12_gram379_left.bind (run row30328Orientation.signs 8 0x807365b7b3a7b2a672a687b5a6b5ba75)) = box30328_12_gram380_run0 := by decide +kernel

private theorem box30328_12_gram380_run : box30328_12_gram379_left.bind (run row30328Orientation.signs 8 0x807365b7b3a7b2a672a687b5a6b5ba75) = box30328_12_gram380_run0 :=
  box30328_12_gram380_run0_eq

private def box30328_12_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram380_run0 0 0 0 5 (182923577977626) false).map Grid.toRows)
private def box30328_12_gram380_left : Option (Grid 12) := box30328_12_gram380_leftRows.map Grid.ofRows
private theorem box30328_12_gram380_left_eq : splitChild? row30328Orientation.signs box30328_12_gram380_run0 0 0 0 5 (182923577977626) false = box30328_12_gram380_left := by decide +kernel

private def box30328_12_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram380_run0 0 0 0 5 (182923577977626) true).map Grid.toRows)
private def box30328_12_gram380_right : Option (Grid 12) := box30328_12_gram380_rightRows.map Grid.ofRows
private theorem box30328_12_gram380_right_eq : splitChild? row30328Orientation.signs box30328_12_gram380_run0 0 0 0 5 (182923577977626) true = box30328_12_gram380_right := by decide +kernel

private def box30328_12_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram380_left.bind (run row30328Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30328_12_gram381_run0 : Option (Grid 12) := box30328_12_gram381_run0Rows.map Grid.ofRows
private theorem box30328_12_gram381_run0_eq : (box30328_12_gram380_left.bind (run row30328Orientation.signs 1 0x6052)) = box30328_12_gram381_run0 := by decide +kernel

private theorem box30328_12_gram381_run : box30328_12_gram380_left.bind (run row30328Orientation.signs 1 0x6052) = box30328_12_gram381_run0 :=
  box30328_12_gram381_run0_eq

private def box30328_12_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram381_run0 0 0 0 7 (136392300865726) false).map Grid.toRows)
private def box30328_12_gram381_left : Option (Grid 12) := box30328_12_gram381_leftRows.map Grid.ofRows
private theorem box30328_12_gram381_left_eq : splitChild? row30328Orientation.signs box30328_12_gram381_run0 0 0 0 7 (136392300865726) false = box30328_12_gram381_left := by decide +kernel

private def box30328_12_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram381_run0 0 0 0 7 (136392300865726) true).map Grid.toRows)
private def box30328_12_gram381_right : Option (Grid 12) := box30328_12_gram381_rightRows.map Grid.ofRows
private theorem box30328_12_gram381_right_eq : splitChild? row30328Orientation.signs box30328_12_gram381_run0 0 0 0 7 (136392300865726) true = box30328_12_gram381_right := by decide +kernel

private def box30328_12_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram381_left.bind (run row30328Orientation.signs 14 0x87608730763063b8b376805263708250823082b6637272a086703270))).map Grid.toRows)
private def box30328_12_gram382_run0 : Option (Grid 12) := box30328_12_gram382_run0Rows.map Grid.ofRows
private theorem box30328_12_gram382_run0_eq : (box30328_12_gram381_left.bind (run row30328Orientation.signs 14 0x87608730763063b8b376805263708250823082b6637272a086703270)) = box30328_12_gram382_run0 := by decide +kernel

private theorem box30328_12_gram382_run : box30328_12_gram381_left.bind (run row30328Orientation.signs 14 0x87608730763063b8b376805263708250823082b6637272a086703270) = box30328_12_gram382_run0 :=
  box30328_12_gram382_run0_eq

def box30328_12_gram382 : Tree 12 := .close 14 0x87608730763063b8b376805263708250823082b6637272a086703270
private theorem box30328_12_gram382_checked : box30328_12_gram382.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram381_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram382_run (by decide +kernel)

private def box30328_12_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram381_right.bind (run row30328Orientation.signs 10 0x8073805287608250823082b68073867032707230))).map Grid.toRows)
private def box30328_12_gram383_run0 : Option (Grid 12) := box30328_12_gram383_run0Rows.map Grid.ofRows
private theorem box30328_12_gram383_run0_eq : (box30328_12_gram381_right.bind (run row30328Orientation.signs 10 0x8073805287608250823082b68073867032707230)) = box30328_12_gram383_run0 := by decide +kernel

private theorem box30328_12_gram383_run : box30328_12_gram381_right.bind (run row30328Orientation.signs 10 0x8073805287608250823082b68073867032707230) = box30328_12_gram383_run0 :=
  box30328_12_gram383_run0_eq

def box30328_12_gram383 : Tree 12 := .close 10 0x8073805287608250823082b68073867032707230
private theorem box30328_12_gram383_checked : box30328_12_gram383.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram381_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram383_run (by decide +kernel)

def box30328_12_gram381 : Tree 12 := .split 1 0x6052 0 7 (136392300865726) box30328_12_gram382 box30328_12_gram383
private theorem box30328_12_gram381_checked : box30328_12_gram381.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram380_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram381_run box30328_12_gram381_left_eq box30328_12_gram381_right_eq box30328_12_gram382_checked box30328_12_gram383_checked

private def box30328_12_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram380_right.bind (run row30328Orientation.signs 8 0x876565206052652060526520a0526052))).map Grid.toRows)
private def box30328_12_gram384_run0 : Option (Grid 12) := box30328_12_gram384_run0Rows.map Grid.ofRows
private theorem box30328_12_gram384_run0_eq : (box30328_12_gram380_right.bind (run row30328Orientation.signs 8 0x876565206052652060526520a0526052)) = box30328_12_gram384_run0 := by decide +kernel

private theorem box30328_12_gram384_run : box30328_12_gram380_right.bind (run row30328Orientation.signs 8 0x876565206052652060526520a0526052) = box30328_12_gram384_run0 :=
  box30328_12_gram384_run0_eq

private def box30328_12_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram384_run0 0 0 0 7 (136392300865726) false).map Grid.toRows)
private def box30328_12_gram384_left : Option (Grid 12) := box30328_12_gram384_leftRows.map Grid.ofRows
private theorem box30328_12_gram384_left_eq : splitChild? row30328Orientation.signs box30328_12_gram384_run0 0 0 0 7 (136392300865726) false = box30328_12_gram384_left := by decide +kernel

private def box30328_12_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram384_run0 0 0 0 7 (136392300865726) true).map Grid.toRows)
private def box30328_12_gram384_right : Option (Grid 12) := box30328_12_gram384_rightRows.map Grid.ofRows
private theorem box30328_12_gram384_right_eq : splitChild? row30328Orientation.signs box30328_12_gram384_run0 0 0 0 7 (136392300865726) true = box30328_12_gram384_right := by decide +kernel

private def box30328_12_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram384_left.bind (run row30328Orientation.signs 18 0x652060b8b076b08580738052605287608250823082b687658073657272a032a08670a370))).map Grid.toRows)
private def box30328_12_gram385_run0 : Option (Grid 12) := box30328_12_gram385_run0Rows.map Grid.ofRows
private theorem box30328_12_gram385_run0_eq : (box30328_12_gram384_left.bind (run row30328Orientation.signs 18 0x652060b8b076b08580738052605287608250823082b687658073657272a032a08670a370)) = box30328_12_gram385_run0 := by decide +kernel

private theorem box30328_12_gram385_run : box30328_12_gram384_left.bind (run row30328Orientation.signs 18 0x652060b8b076b08580738052605287608250823082b687658073657272a032a08670a370) = box30328_12_gram385_run0 :=
  box30328_12_gram385_run0_eq

def box30328_12_gram385 : Tree 12 := .close 18 0x652060b8b076b08580738052605287608250823082b687658073657272a032a08670a370
private theorem box30328_12_gram385_checked : box30328_12_gram385.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram384_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram385_run (by decide +kernel)

private def box30328_12_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram384_right.bind (run row30328Orientation.signs 13 0x8073805282a0a8608760a8508230a8b782b68675a07380733270))).map Grid.toRows)
private def box30328_12_gram386_run0 : Option (Grid 12) := box30328_12_gram386_run0Rows.map Grid.ofRows
private theorem box30328_12_gram386_run0_eq : (box30328_12_gram384_right.bind (run row30328Orientation.signs 13 0x8073805282a0a8608760a8508230a8b782b68675a07380733270)) = box30328_12_gram386_run0 := by decide +kernel

private theorem box30328_12_gram386_run : box30328_12_gram384_right.bind (run row30328Orientation.signs 13 0x8073805282a0a8608760a8508230a8b782b68675a07380733270) = box30328_12_gram386_run0 :=
  box30328_12_gram386_run0_eq

def box30328_12_gram386 : Tree 12 := .close 13 0x8073805282a0a8608760a8508230a8b782b68675a07380733270
private theorem box30328_12_gram386_checked : box30328_12_gram386.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram384_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram386_run (by decide +kernel)

def box30328_12_gram384 : Tree 12 := .split 8 0x876565206052652060526520a0526052 0 7 (136392300865726) box30328_12_gram385 box30328_12_gram386
private theorem box30328_12_gram384_checked : box30328_12_gram384.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram380_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram384_run box30328_12_gram384_left_eq box30328_12_gram384_right_eq box30328_12_gram385_checked box30328_12_gram386_checked

def box30328_12_gram380 : Tree 12 := .split 8 0x807365b7b3a7b2a672a687b5a6b5ba75 0 5 (182923577977626) box30328_12_gram381 box30328_12_gram384
private theorem box30328_12_gram380_checked : box30328_12_gram380.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram379_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram380_run box30328_12_gram380_left_eq box30328_12_gram380_right_eq box30328_12_gram381_checked box30328_12_gram384_checked

private def box30328_12_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram379_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_12_gram387_run0 : Option (Grid 12) := box30328_12_gram387_run0Rows.map Grid.ofRows
private theorem box30328_12_gram387_run0_eq : (box30328_12_gram379_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_12_gram387_run0 := by decide +kernel

private theorem box30328_12_gram387_run : box30328_12_gram379_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_12_gram387_run0 :=
  box30328_12_gram387_run0_eq

def box30328_12_gram387 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_12_gram387_checked : box30328_12_gram387.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram379_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram387_run (by decide +kernel)

def box30328_12_gram379 : Tree 12 := .split 0 0x0 5 7 (-77689531302234) box30328_12_gram380 box30328_12_gram387
private theorem box30328_12_gram379_checked : box30328_12_gram379.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram378_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram379_run box30328_12_gram379_left_eq box30328_12_gram379_right_eq box30328_12_gram380_checked box30328_12_gram387_checked

private def box30328_12_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram378_right.bind (run row30328Orientation.signs 13 0x723032a770a3a273a37232a0a32072a6a073a672a37232707230))).map Grid.toRows)
private def box30328_12_gram388_run0 : Option (Grid 12) := box30328_12_gram388_run0Rows.map Grid.ofRows
private theorem box30328_12_gram388_run0_eq : (box30328_12_gram378_right.bind (run row30328Orientation.signs 13 0x723032a770a3a273a37232a0a32072a6a073a672a37232707230)) = box30328_12_gram388_run0 := by decide +kernel

private theorem box30328_12_gram388_run : box30328_12_gram378_right.bind (run row30328Orientation.signs 13 0x723032a770a3a273a37232a0a32072a6a073a672a37232707230) = box30328_12_gram388_run0 :=
  box30328_12_gram388_run0_eq

def box30328_12_gram388 : Tree 12 := .close 13 0x723032a770a3a273a37232a0a32072a6a073a672a37232707230
private theorem box30328_12_gram388_checked : box30328_12_gram388.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram378_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram388_run (by decide +kernel)

def box30328_12_gram378 : Tree 12 := .split 1 0xa052 0 7 (159657939421676) box30328_12_gram379 box30328_12_gram388
private theorem box30328_12_gram378_checked : box30328_12_gram378.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram370_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram378_run box30328_12_gram378_left_eq box30328_12_gram378_right_eq box30328_12_gram379_checked box30328_12_gram388_checked

def box30328_12_gram370 : Tree 12 := .split 6 0x72a6a6b7ba7575a665b765a7 0 5 (159657939421676) box30328_12_gram371 box30328_12_gram378
theorem box30328_12_gram370_checked : box30328_12_gram370.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram300_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram370_run box30328_12_gram370_left_eq box30328_12_gram370_right_eq box30328_12_gram371_checked box30328_12_gram378_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
