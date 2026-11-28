module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram512_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_13_gram513_run0 : Option (Grid 11) := box17503_13_gram513_run0Rows.map Grid.ofRows
private theorem box17503_13_gram513_run0_eq : (box17503_13_gram512_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_13_gram513_run0 := by decide +kernel

private theorem box17503_13_gram513_run : box17503_13_gram512_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_13_gram513_run0 :=
  box17503_13_gram513_run0_eq

private def box17503_13_gram513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram513_run0 0 0 1 10 (76457783358413) false).map Grid.toRows)
private def box17503_13_gram513_left : Option (Grid 11) := box17503_13_gram513_leftRows.map Grid.ofRows
private theorem box17503_13_gram513_left_eq : splitChild? row17503Orientation.signs box17503_13_gram513_run0 0 0 1 10 (76457783358413) false = box17503_13_gram513_left := by decide +kernel

private def box17503_13_gram513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram513_run0 0 0 1 10 (76457783358413) true).map Grid.toRows)
private def box17503_13_gram513_right : Option (Grid 11) := box17503_13_gram513_rightRows.map Grid.ofRows
private theorem box17503_13_gram513_right_eq : splitChild? row17503Orientation.signs box17503_13_gram513_run0 0 0 1 10 (76457783358413) true = box17503_13_gram513_right := by decide +kernel

private theorem box17503_13_gram514_run : box17503_13_gram513_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram513_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram513_left

private def box17503_13_gram514_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram513_left 0 0 8 10 (-76457783358415) false).map Grid.toRows)
private def box17503_13_gram514_left : Option (Grid 11) := box17503_13_gram514_leftRows.map Grid.ofRows
private theorem box17503_13_gram514_left_eq : splitChild? row17503Orientation.signs box17503_13_gram513_left 0 0 8 10 (-76457783358415) false = box17503_13_gram514_left := by decide +kernel

private def box17503_13_gram514_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram513_left 0 0 8 10 (-76457783358415) true).map Grid.toRows)
private def box17503_13_gram514_right : Option (Grid 11) := box17503_13_gram514_rightRows.map Grid.ofRows
private theorem box17503_13_gram514_right_eq : splitChild? row17503Orientation.signs box17503_13_gram513_left 0 0 8 10 (-76457783358415) true = box17503_13_gram514_right := by decide +kernel

private def box17503_13_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram514_left.bind (run row17503Orientation.signs 8 0xa28582a1a28582a1a25151a8518353a8a083a381))).map Grid.toRows)
private def box17503_13_gram515_run0 : Option (Grid 11) := box17503_13_gram515_run0Rows.map Grid.ofRows
private theorem box17503_13_gram515_run0_eq : (box17503_13_gram514_left.bind (run row17503Orientation.signs 8 0xa28582a1a28582a1a25151a8518353a8a083a381)) = box17503_13_gram515_run0 := by decide +kernel

private def box17503_13_gram515_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram515_run0.bind (run row17503Orientation.signs 2 0xa28582a1))).map Grid.toRows)
private def box17503_13_gram515_run8 : Option (Grid 11) := box17503_13_gram515_run8Rows.map Grid.ofRows
private theorem box17503_13_gram515_run8_eq : (box17503_13_gram515_run0.bind (run row17503Orientation.signs 2 0xa28582a1)) = box17503_13_gram515_run8 := by decide +kernel

private theorem box17503_13_gram515_run : box17503_13_gram514_left.bind (run row17503Orientation.signs 10 0xa28582a1a28582a1a25151a8518353a8a083a381) = box17503_13_gram515_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa28582a1a28582a1a25151a8518353a8a083a381 box17503_13_gram515_run0_eq (box17503_13_gram515_run8_eq)

private def box17503_13_gram515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram515_run8 0 0 1 8 (128102879811978) false).map Grid.toRows)
private def box17503_13_gram515_left : Option (Grid 11) := box17503_13_gram515_leftRows.map Grid.ofRows
private theorem box17503_13_gram515_left_eq : splitChild? row17503Orientation.signs box17503_13_gram515_run8 0 0 1 8 (128102879811978) false = box17503_13_gram515_left := by decide +kernel

private def box17503_13_gram515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram515_run8 0 0 1 8 (128102879811978) true).map Grid.toRows)
private def box17503_13_gram515_right : Option (Grid 11) := box17503_13_gram515_rightRows.map Grid.ofRows
private theorem box17503_13_gram515_right_eq : splitChild? row17503Orientation.signs box17503_13_gram515_run8 0 0 1 8 (128102879811978) true = box17503_13_gram515_right := by decide +kernel

private def box17503_13_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram515_left.bind (run row17503Orientation.signs 3 0xa87387a18731))).map Grid.toRows)
private def box17503_13_gram516_run0 : Option (Grid 11) := box17503_13_gram516_run0Rows.map Grid.ofRows
private theorem box17503_13_gram516_run0_eq : (box17503_13_gram515_left.bind (run row17503Orientation.signs 3 0xa87387a18731)) = box17503_13_gram516_run0 := by decide +kernel

private theorem box17503_13_gram516_run : box17503_13_gram515_left.bind (run row17503Orientation.signs 3 0xa87387a18731) = box17503_13_gram516_run0 :=
  box17503_13_gram516_run0_eq

def box17503_13_gram516 : Tree 11 := .close 3 0xa87387a18731
private theorem box17503_13_gram516_checked : box17503_13_gram516.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram515_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram516_run (by decide +kernel)

private def box17503_13_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram515_right.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97475a197817481873184a082a021a05187a087a28571837083817387a182a14081a28587a384a182a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram517_run0 : Option (Grid 11) := box17503_13_gram517_run0Rows.map Grid.ofRows
private theorem box17503_13_gram517_run0_eq : (box17503_13_gram515_right.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97475a197817481873184a082a021a05187a087a28571837083817387a182a14081a28587a384a182a1a381a0818031)) = box17503_13_gram517_run0 := by decide +kernel

private def box17503_13_gram517_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram517_run0.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97475a197817481873184a082a021a05187a087a28571837083817387a182a1))).map Grid.toRows)
private def box17503_13_gram517_run8 : Option (Grid 11) := box17503_13_gram517_run8Rows.map Grid.ofRows
private theorem box17503_13_gram517_run8_eq : (box17503_13_gram517_run0.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97475a197817481873184a082a021a05187a087a28571837083817387a182a1)) = box17503_13_gram517_run8 := by decide +kernel

private def box17503_13_gram517_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram517_run8.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97475a197817481873184a082a021a0))).map Grid.toRows)
private def box17503_13_gram517_run16 : Option (Grid 11) := box17503_13_gram517_run16Rows.map Grid.ofRows
private theorem box17503_13_gram517_run16_eq : (box17503_13_gram517_run8.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97475a197817481873184a082a021a0)) = box17503_13_gram517_run16 := by decide +kernel

private def box17503_13_gram517_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram517_run16.bind (run row17503Orientation.signs 5 0x21a99276a28572859184))).map Grid.toRows)
private def box17503_13_gram517_run24 : Option (Grid 11) := box17503_13_gram517_run24Rows.map Grid.ofRows
private theorem box17503_13_gram517_run24_eq : (box17503_13_gram517_run16.bind (run row17503Orientation.signs 5 0x21a99276a28572859184)) = box17503_13_gram517_run24 := by decide +kernel

private theorem box17503_13_gram517_run : box17503_13_gram515_right.bind (run row17503Orientation.signs 29 0x21a99276a28572859184a97475a197817481873184a082a021a05187a087a28571837083817387a182a14081a28587a384a182a1a381a0818031) = box17503_13_gram517_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x21a99276a28572859184a97475a197817481873184a082a021a05187a087a28571837083817387a182a14081a28587a384a182a1a381a0818031 box17503_13_gram517_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x21a99276a28572859184a97475a197817481873184a082a021a05187a087a28571837083817387a182a1 box17503_13_gram517_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x21a99276a28572859184a97475a197817481873184a082a021a0 box17503_13_gram517_run16_eq (box17503_13_gram517_run24_eq)))

def box17503_13_gram517 : Tree 11 := .close 29 0x21a99276a28572859184a97475a197817481873184a082a021a05187a087a28571837083817387a182a14081a28587a384a182a1a381a0818031
private theorem box17503_13_gram517_checked : box17503_13_gram517.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram515_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram517_run (by decide +kernel)

def box17503_13_gram515 : Tree 11 := .split 10 0xa28582a1a28582a1a25151a8518353a8a083a381 1 8 (128102879811978) box17503_13_gram516 box17503_13_gram517
private theorem box17503_13_gram515_checked : box17503_13_gram515.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram514_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram515_run box17503_13_gram515_left_eq box17503_13_gram515_right_eq box17503_13_gram516_checked box17503_13_gram517_checked

private def box17503_13_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram514_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_13_gram518_run0 : Option (Grid 11) := box17503_13_gram518_run0Rows.map Grid.ofRows
private theorem box17503_13_gram518_run0_eq : (box17503_13_gram514_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_13_gram518_run0 := by decide +kernel

private theorem box17503_13_gram518_run : box17503_13_gram514_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_13_gram518_run0 :=
  box17503_13_gram518_run0_eq

def box17503_13_gram518 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_13_gram518_checked : box17503_13_gram518.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram514_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram518_run (by decide +kernel)

def box17503_13_gram514 : Tree 11 := .split 0 0x0 8 10 (-76457783358415) box17503_13_gram515 box17503_13_gram518
private theorem box17503_13_gram514_checked : box17503_13_gram514.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram513_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram514_run box17503_13_gram514_left_eq box17503_13_gram514_right_eq box17503_13_gram515_checked box17503_13_gram518_checked

private def box17503_13_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram513_right.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_13_gram519_run0 : Option (Grid 11) := box17503_13_gram519_run0Rows.map Grid.ofRows
private theorem box17503_13_gram519_run0_eq : (box17503_13_gram513_right.bind (run row17503Orientation.signs 1 0xa371)) = box17503_13_gram519_run0 := by decide +kernel

private theorem box17503_13_gram519_run : box17503_13_gram513_right.bind (run row17503Orientation.signs 1 0xa371) = box17503_13_gram519_run0 :=
  box17503_13_gram519_run0_eq

private def box17503_13_gram519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram519_run0 0 0 8 10 (-76457783358415) false).map Grid.toRows)
private def box17503_13_gram519_left : Option (Grid 11) := box17503_13_gram519_leftRows.map Grid.ofRows
private theorem box17503_13_gram519_left_eq : splitChild? row17503Orientation.signs box17503_13_gram519_run0 0 0 8 10 (-76457783358415) false = box17503_13_gram519_left := by decide +kernel

private def box17503_13_gram519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram519_run0 0 0 8 10 (-76457783358415) true).map Grid.toRows)
private def box17503_13_gram519_right : Option (Grid 11) := box17503_13_gram519_rightRows.map Grid.ofRows
private theorem box17503_13_gram519_right_eq : splitChild? row17503Orientation.signs box17503_13_gram519_run0 0 0 8 10 (-76457783358415) true = box17503_13_gram519_right := by decide +kernel

private def box17503_13_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram519_left.bind (run row17503Orientation.signs 3 0x53a8a083a381))).map Grid.toRows)
private def box17503_13_gram520_run0 : Option (Grid 11) := box17503_13_gram520_run0Rows.map Grid.ofRows
private theorem box17503_13_gram520_run0_eq : (box17503_13_gram519_left.bind (run row17503Orientation.signs 3 0x53a8a083a381)) = box17503_13_gram520_run0 := by decide +kernel

private theorem box17503_13_gram520_run : box17503_13_gram519_left.bind (run row17503Orientation.signs 3 0x53a8a083a381) = box17503_13_gram520_run0 :=
  box17503_13_gram520_run0_eq

private def box17503_13_gram520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram520_run0 0 0 1 8 (128102879811978) false).map Grid.toRows)
private def box17503_13_gram520_left : Option (Grid 11) := box17503_13_gram520_leftRows.map Grid.ofRows
private theorem box17503_13_gram520_left_eq : splitChild? row17503Orientation.signs box17503_13_gram520_run0 0 0 1 8 (128102879811978) false = box17503_13_gram520_left := by decide +kernel

private def box17503_13_gram520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram520_run0 0 0 1 8 (128102879811978) true).map Grid.toRows)
private def box17503_13_gram520_right : Option (Grid 11) := box17503_13_gram520_rightRows.map Grid.ofRows
private theorem box17503_13_gram520_right_eq : splitChild? row17503Orientation.signs box17503_13_gram520_run0 0 0 1 8 (128102879811978) true = box17503_13_gram520_right := by decide +kernel

private def box17503_13_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram520_left.bind (run row17503Orientation.signs 8 0x75a272a12130a28582a03280a28582a0a28582a0a28582a0a28582a0a28582a1a285a07382a14081a25151a870a85183a381a08187318031))).map Grid.toRows)
private def box17503_13_gram521_run0 : Option (Grid 11) := box17503_13_gram521_run0Rows.map Grid.ofRows
private theorem box17503_13_gram521_run0_eq : (box17503_13_gram520_left.bind (run row17503Orientation.signs 8 0x75a272a12130a28582a03280a28582a0a28582a0a28582a0a28582a0a28582a1a285a07382a14081a25151a870a85183a381a08187318031)) = box17503_13_gram521_run0 := by decide +kernel

private def box17503_13_gram521_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram521_run0.bind (run row17503Orientation.signs 8 0x75a272a12130a28582a03280a28582a0a28582a0a28582a0a28582a0a28582a1a285a07382a14081))).map Grid.toRows)
private def box17503_13_gram521_run8 : Option (Grid 11) := box17503_13_gram521_run8Rows.map Grid.ofRows
private theorem box17503_13_gram521_run8_eq : (box17503_13_gram521_run0.bind (run row17503Orientation.signs 8 0x75a272a12130a28582a03280a28582a0a28582a0a28582a0a28582a0a28582a1a285a07382a14081)) = box17503_13_gram521_run8 := by decide +kernel

private def box17503_13_gram521_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram521_run8.bind (run row17503Orientation.signs 8 0x75a272a12130a28582a03280a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_13_gram521_run16 : Option (Grid 11) := box17503_13_gram521_run16Rows.map Grid.ofRows
private theorem box17503_13_gram521_run16_eq : (box17503_13_gram521_run8.bind (run row17503Orientation.signs 8 0x75a272a12130a28582a03280a28582a0a28582a0a28582a0)) = box17503_13_gram521_run16 := by decide +kernel

private def box17503_13_gram521_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram521_run16.bind (run row17503Orientation.signs 4 0x75a272a12130a285))).map Grid.toRows)
private def box17503_13_gram521_run24 : Option (Grid 11) := box17503_13_gram521_run24Rows.map Grid.ofRows
private theorem box17503_13_gram521_run24_eq : (box17503_13_gram521_run16.bind (run row17503Orientation.signs 4 0x75a272a12130a285)) = box17503_13_gram521_run24 := by decide +kernel

private theorem box17503_13_gram521_run : box17503_13_gram520_left.bind (run row17503Orientation.signs 28 0x75a272a12130a28582a03280a28582a0a28582a0a28582a0a28582a0a28582a1a285a07382a14081a25151a870a85183a381a08187318031) = box17503_13_gram521_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x75a272a12130a28582a03280a28582a0a28582a0a28582a0a28582a0a28582a1a285a07382a14081a25151a870a85183a381a08187318031 box17503_13_gram521_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x75a272a12130a28582a03280a28582a0a28582a0a28582a0a28582a0a28582a1a285a07382a14081 box17503_13_gram521_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x75a272a12130a28582a03280a28582a0a28582a0a28582a0 box17503_13_gram521_run16_eq (box17503_13_gram521_run24_eq)))

private def box17503_13_gram521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram521_run24 0 0 1 10 (88835589508000) false).map Grid.toRows)
private def box17503_13_gram521_left : Option (Grid 11) := box17503_13_gram521_leftRows.map Grid.ofRows
private theorem box17503_13_gram521_left_eq : splitChild? row17503Orientation.signs box17503_13_gram521_run24 0 0 1 10 (88835589508000) false = box17503_13_gram521_left := by decide +kernel

private def box17503_13_gram521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram521_run24 0 0 1 10 (88835589508000) true).map Grid.toRows)
private def box17503_13_gram521_right : Option (Grid 11) := box17503_13_gram521_rightRows.map Grid.ofRows
private theorem box17503_13_gram521_right_eq : splitChild? row17503Orientation.signs box17503_13_gram521_run24 0 0 1 10 (88835589508000) true = box17503_13_gram521_right := by decide +kernel

private def box17503_13_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram521_left.bind (run row17503Orientation.signs 5 0x87a1873171a887a575a1))).map Grid.toRows)
private def box17503_13_gram522_run0 : Option (Grid 11) := box17503_13_gram522_run0Rows.map Grid.ofRows
private theorem box17503_13_gram522_run0_eq : (box17503_13_gram521_left.bind (run row17503Orientation.signs 5 0x87a1873171a887a575a1)) = box17503_13_gram522_run0 := by decide +kernel

private theorem box17503_13_gram522_run : box17503_13_gram521_left.bind (run row17503Orientation.signs 5 0x87a1873171a887a575a1) = box17503_13_gram522_run0 :=
  box17503_13_gram522_run0_eq

def box17503_13_gram522 : Tree 11 := .close 5 0x87a1873171a887a575a1
private theorem box17503_13_gram522_checked : box17503_13_gram522.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram521_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram522_run (by decide +kernel)

private def box17503_13_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram521_right.bind (run row17503Orientation.signs 8 0xa4204298a0879276a285728587a175a192a1a98197814081873184a082a042a021a071a851a8a08787a5918475a184a1))).map Grid.toRows)
private def box17503_13_gram523_run0 : Option (Grid 11) := box17503_13_gram523_run0Rows.map Grid.ofRows
private theorem box17503_13_gram523_run0_eq : (box17503_13_gram521_right.bind (run row17503Orientation.signs 8 0xa4204298a0879276a285728587a175a192a1a98197814081873184a082a042a021a071a851a8a08787a5918475a184a1)) = box17503_13_gram523_run0 := by decide +kernel

private def box17503_13_gram523_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram523_run0.bind (run row17503Orientation.signs 8 0xa4204298a0879276a285728587a175a192a1a98197814081873184a082a042a0))).map Grid.toRows)
private def box17503_13_gram523_run8 : Option (Grid 11) := box17503_13_gram523_run8Rows.map Grid.ofRows
private theorem box17503_13_gram523_run8_eq : (box17503_13_gram523_run0.bind (run row17503Orientation.signs 8 0xa4204298a0879276a285728587a175a192a1a98197814081873184a082a042a0)) = box17503_13_gram523_run8 := by decide +kernel

private def box17503_13_gram523_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram523_run8.bind (run row17503Orientation.signs 8 0xa4204298a0879276a285728587a175a1))).map Grid.toRows)
private def box17503_13_gram523_run16 : Option (Grid 11) := box17503_13_gram523_run16Rows.map Grid.ofRows
private theorem box17503_13_gram523_run16_eq : (box17503_13_gram523_run8.bind (run row17503Orientation.signs 8 0xa4204298a0879276a285728587a175a1)) = box17503_13_gram523_run16 := by decide +kernel

private theorem box17503_13_gram523_run : box17503_13_gram521_right.bind (run row17503Orientation.signs 24 0xa4204298a0879276a285728587a175a192a1a98197814081873184a082a042a021a071a851a8a08787a5918475a184a1) = box17503_13_gram523_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa4204298a0879276a285728587a175a192a1a98197814081873184a082a042a021a071a851a8a08787a5918475a184a1 box17503_13_gram523_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa4204298a0879276a285728587a175a192a1a98197814081873184a082a042a0 box17503_13_gram523_run8_eq (box17503_13_gram523_run16_eq))

def box17503_13_gram523 : Tree 11 := .close 24 0xa4204298a0879276a285728587a175a192a1a98197814081873184a082a042a021a071a851a8a08787a5918475a184a1
private theorem box17503_13_gram523_checked : box17503_13_gram523.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram521_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram523_run (by decide +kernel)

def box17503_13_gram521 : Tree 11 := .split 28 0x75a272a12130a28582a03280a28582a0a28582a0a28582a0a28582a0a28582a1a285a07382a14081a25151a870a85183a381a08187318031 1 10 (88835589508000) box17503_13_gram522 box17503_13_gram523
private theorem box17503_13_gram521_checked : box17503_13_gram521.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram520_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram521_run box17503_13_gram521_left_eq box17503_13_gram521_right_eq box17503_13_gram522_checked box17503_13_gram523_checked

private def box17503_13_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram520_right.bind (run row17503Orientation.signs 4 0x518353a8a3818031))).map Grid.toRows)
private def box17503_13_gram524_run0 : Option (Grid 11) := box17503_13_gram524_run0Rows.map Grid.ofRows
private theorem box17503_13_gram524_run0_eq : (box17503_13_gram520_right.bind (run row17503Orientation.signs 4 0x518353a8a3818031)) = box17503_13_gram524_run0 := by decide +kernel

private theorem box17503_13_gram524_run : box17503_13_gram520_right.bind (run row17503Orientation.signs 4 0x518353a8a3818031) = box17503_13_gram524_run0 :=
  box17503_13_gram524_run0_eq

private def box17503_13_gram524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram524_run0 0 0 1 10 (88835589508000) false).map Grid.toRows)
private def box17503_13_gram524_left : Option (Grid 11) := box17503_13_gram524_leftRows.map Grid.ofRows
private theorem box17503_13_gram524_left_eq : splitChild? row17503Orientation.signs box17503_13_gram524_run0 0 0 1 10 (88835589508000) false = box17503_13_gram524_left := by decide +kernel

private def box17503_13_gram524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram524_run0 0 0 1 10 (88835589508000) true).map Grid.toRows)
private def box17503_13_gram524_right : Option (Grid 11) := box17503_13_gram524_rightRows.map Grid.ofRows
private theorem box17503_13_gram524_right_eq : splitChild? row17503Orientation.signs box17503_13_gram524_run0 0 0 1 10 (88835589508000) true = box17503_13_gram524_right := by decide +kernel

private def box17503_13_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram524_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a1978182a07480a0877183708387a14081a25151a887a384a1a381a081))).map Grid.toRows)
private def box17503_13_gram525_run0 : Option (Grid 11) := box17503_13_gram525_run0Rows.map Grid.ofRows
private theorem box17503_13_gram525_run0_eq : (box17503_13_gram524_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a1978182a07480a0877183708387a14081a25151a887a384a1a381a081)) = box17503_13_gram525_run0 := by decide +kernel

private def box17503_13_gram525_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram525_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a1978182a07480a08771837083))).map Grid.toRows)
private def box17503_13_gram525_run8 : Option (Grid 11) := box17503_13_gram525_run8Rows.map Grid.ofRows
private theorem box17503_13_gram525_run8_eq : (box17503_13_gram525_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a1978182a07480a08771837083)) = box17503_13_gram525_run8 := by decide +kernel

private def box17503_13_gram525_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram525_run8.bind (run row17503Orientation.signs 7 0xa21021a99276a28572859184a974))).map Grid.toRows)
private def box17503_13_gram525_run16 : Option (Grid 11) := box17503_13_gram525_run16Rows.map Grid.ofRows
private theorem box17503_13_gram525_run16_eq : (box17503_13_gram525_run8.bind (run row17503Orientation.signs 7 0xa21021a99276a28572859184a974)) = box17503_13_gram525_run16 := by decide +kernel

private theorem box17503_13_gram525_run : box17503_13_gram524_left.bind (run row17503Orientation.signs 23 0xa21021a99276a28572859184a97475a174a1978182a07480a0877183708387a14081a25151a887a384a1a381a081) = box17503_13_gram525_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa21021a99276a28572859184a97475a174a1978182a07480a0877183708387a14081a25151a887a384a1a381a081 box17503_13_gram525_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa21021a99276a28572859184a97475a174a1978182a07480a08771837083 box17503_13_gram525_run8_eq (box17503_13_gram525_run16_eq))

def box17503_13_gram525 : Tree 11 := .close 23 0xa21021a99276a28572859184a97475a174a1978182a07480a0877183708387a14081a25151a887a384a1a381a081
private theorem box17503_13_gram525_checked : box17503_13_gram525.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram524_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram525_run (by decide +kernel)

private def box17503_13_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram524_right.bind (run row17503Orientation.signs 8 0xa1929172976292a172a1a92121a021a99276a2857285a981978182a0a285918475a184a082a05187a0877183708387a175a14081a25175a851a887a384a1a081a371))).map Grid.toRows)
private def box17503_13_gram526_run0 : Option (Grid 11) := box17503_13_gram526_run0Rows.map Grid.ofRows
private theorem box17503_13_gram526_run0_eq : (box17503_13_gram524_right.bind (run row17503Orientation.signs 8 0xa1929172976292a172a1a92121a021a99276a2857285a981978182a0a285918475a184a082a05187a0877183708387a175a14081a25175a851a887a384a1a081a371)) = box17503_13_gram526_run0 := by decide +kernel

private def box17503_13_gram526_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram526_run0.bind (run row17503Orientation.signs 8 0xa1929172976292a172a1a92121a021a99276a2857285a981978182a0a285918475a184a082a05187a0877183708387a175a1))).map Grid.toRows)
private def box17503_13_gram526_run8 : Option (Grid 11) := box17503_13_gram526_run8Rows.map Grid.ofRows
private theorem box17503_13_gram526_run8_eq : (box17503_13_gram526_run0.bind (run row17503Orientation.signs 8 0xa1929172976292a172a1a92121a021a99276a2857285a981978182a0a285918475a184a082a05187a0877183708387a175a1)) = box17503_13_gram526_run8 := by decide +kernel

private def box17503_13_gram526_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram526_run8.bind (run row17503Orientation.signs 8 0xa1929172976292a172a1a92121a021a99276a2857285a981978182a0a285918475a1))).map Grid.toRows)
private def box17503_13_gram526_run16 : Option (Grid 11) := box17503_13_gram526_run16Rows.map Grid.ofRows
private theorem box17503_13_gram526_run16_eq : (box17503_13_gram526_run8.bind (run row17503Orientation.signs 8 0xa1929172976292a172a1a92121a021a99276a2857285a981978182a0a285918475a1)) = box17503_13_gram526_run16 := by decide +kernel

private def box17503_13_gram526_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram526_run16.bind (run row17503Orientation.signs 8 0xa1929172976292a172a1a92121a021a99276))).map Grid.toRows)
private def box17503_13_gram526_run24 : Option (Grid 11) := box17503_13_gram526_run24Rows.map Grid.ofRows
private theorem box17503_13_gram526_run24_eq : (box17503_13_gram526_run16.bind (run row17503Orientation.signs 8 0xa1929172976292a172a1a92121a021a99276)) = box17503_13_gram526_run24 := by decide +kernel

private def box17503_13_gram526_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram526_run24.bind (run row17503Orientation.signs 1 0xa192))).map Grid.toRows)
private def box17503_13_gram526_run32 : Option (Grid 11) := box17503_13_gram526_run32Rows.map Grid.ofRows
private theorem box17503_13_gram526_run32_eq : (box17503_13_gram526_run24.bind (run row17503Orientation.signs 1 0xa192)) = box17503_13_gram526_run32 := by decide +kernel

private theorem box17503_13_gram526_run : box17503_13_gram524_right.bind (run row17503Orientation.signs 33 0xa1929172976292a172a1a92121a021a99276a2857285a981978182a0a285918475a184a082a05187a0877183708387a175a14081a25175a851a887a384a1a081a371) = box17503_13_gram526_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa1929172976292a172a1a92121a021a99276a2857285a981978182a0a285918475a184a082a05187a0877183708387a175a14081a25175a851a887a384a1a081a371 box17503_13_gram526_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa1929172976292a172a1a92121a021a99276a2857285a981978182a0a285918475a184a082a05187a0877183708387a175a1 box17503_13_gram526_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa1929172976292a172a1a92121a021a99276a2857285a981978182a0a285918475a1 box17503_13_gram526_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa1929172976292a172a1a92121a021a99276 box17503_13_gram526_run24_eq (box17503_13_gram526_run32_eq))))

def box17503_13_gram526 : Tree 11 := .close 33 0xa1929172976292a172a1a92121a021a99276a2857285a981978182a0a285918475a184a082a05187a0877183708387a175a14081a25175a851a887a384a1a081a371
private theorem box17503_13_gram526_checked : box17503_13_gram526.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram524_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram526_run (by decide +kernel)

def box17503_13_gram524 : Tree 11 := .split 4 0x518353a8a3818031 1 10 (88835589508000) box17503_13_gram525 box17503_13_gram526
private theorem box17503_13_gram524_checked : box17503_13_gram524.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram520_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram524_run box17503_13_gram524_left_eq box17503_13_gram524_right_eq box17503_13_gram525_checked box17503_13_gram526_checked

def box17503_13_gram520 : Tree 11 := .split 3 0x53a8a083a381 1 8 (128102879811978) box17503_13_gram521 box17503_13_gram524
private theorem box17503_13_gram520_checked : box17503_13_gram520.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram519_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram520_run box17503_13_gram520_left_eq box17503_13_gram520_right_eq box17503_13_gram521_checked box17503_13_gram524_checked

private def box17503_13_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram519_right.bind (run row17503Orientation.signs 3 0x53a8a083a381))).map Grid.toRows)
private def box17503_13_gram527_run0 : Option (Grid 11) := box17503_13_gram527_run0Rows.map Grid.ofRows
private theorem box17503_13_gram527_run0_eq : (box17503_13_gram519_right.bind (run row17503Orientation.signs 3 0x53a8a083a381)) = box17503_13_gram527_run0 := by decide +kernel

private theorem box17503_13_gram527_run : box17503_13_gram519_right.bind (run row17503Orientation.signs 3 0x53a8a083a381) = box17503_13_gram527_run0 :=
  box17503_13_gram527_run0_eq

private def box17503_13_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram527_run0 0 0 1 8 (128102879811978) false).map Grid.toRows)
private def box17503_13_gram527_left : Option (Grid 11) := box17503_13_gram527_leftRows.map Grid.ofRows
private theorem box17503_13_gram527_left_eq : splitChild? row17503Orientation.signs box17503_13_gram527_run0 0 0 1 8 (128102879811978) false = box17503_13_gram527_left := by decide +kernel

private def box17503_13_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram527_run0 0 0 1 8 (128102879811978) true).map Grid.toRows)
private def box17503_13_gram527_right : Option (Grid 11) := box17503_13_gram527_rightRows.map Grid.ofRows
private theorem box17503_13_gram527_right_eq : splitChild? row17503Orientation.signs box17503_13_gram527_run0 0 0 1 8 (128102879811978) true = box17503_13_gram527_right := by decide +kernel

private def box17503_13_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram527_left.bind (run row17503Orientation.signs 3 0xa87387a18731))).map Grid.toRows)
private def box17503_13_gram528_run0 : Option (Grid 11) := box17503_13_gram528_run0Rows.map Grid.ofRows
private theorem box17503_13_gram528_run0_eq : (box17503_13_gram527_left.bind (run row17503Orientation.signs 3 0xa87387a18731)) = box17503_13_gram528_run0 := by decide +kernel

private theorem box17503_13_gram528_run : box17503_13_gram527_left.bind (run row17503Orientation.signs 3 0xa87387a18731) = box17503_13_gram528_run0 :=
  box17503_13_gram528_run0_eq

def box17503_13_gram528 : Tree 11 := .close 3 0xa87387a18731
private theorem box17503_13_gram528_checked : box17503_13_gram528.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram527_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram528_run (by decide +kernel)

private def box17503_13_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram527_right.bind (run row17503Orientation.signs 6 0x51a887a35183a381a0818031))).map Grid.toRows)
private def box17503_13_gram529_run0 : Option (Grid 11) := box17503_13_gram529_run0Rows.map Grid.ofRows
private theorem box17503_13_gram529_run0_eq : (box17503_13_gram527_right.bind (run row17503Orientation.signs 6 0x51a887a35183a381a0818031)) = box17503_13_gram529_run0 := by decide +kernel

private theorem box17503_13_gram529_run : box17503_13_gram527_right.bind (run row17503Orientation.signs 6 0x51a887a35183a381a0818031) = box17503_13_gram529_run0 :=
  box17503_13_gram529_run0_eq

private def box17503_13_gram529_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram529_run0 0 0 1 10 (88835589508000) false).map Grid.toRows)
private def box17503_13_gram529_left : Option (Grid 11) := box17503_13_gram529_leftRows.map Grid.ofRows
private theorem box17503_13_gram529_left_eq : splitChild? row17503Orientation.signs box17503_13_gram529_run0 0 0 1 10 (88835589508000) false = box17503_13_gram529_left := by decide +kernel

private def box17503_13_gram529_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram529_run0 0 0 1 10 (88835589508000) true).map Grid.toRows)
private def box17503_13_gram529_right : Option (Grid 11) := box17503_13_gram529_rightRows.map Grid.ofRows
private theorem box17503_13_gram529_right_eq : splitChild? row17503Orientation.signs box17503_13_gram529_run0 0 0 1 10 (88835589508000) true = box17503_13_gram529_right := by decide +kernel

private def box17503_13_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram529_left.bind (run row17503Orientation.signs 2 0x817387a1))).map Grid.toRows)
private def box17503_13_gram530_run0 : Option (Grid 11) := box17503_13_gram530_run0Rows.map Grid.ofRows
private theorem box17503_13_gram530_run0_eq : (box17503_13_gram529_left.bind (run row17503Orientation.signs 2 0x817387a1)) = box17503_13_gram530_run0 := by decide +kernel

private theorem box17503_13_gram530_run : box17503_13_gram529_left.bind (run row17503Orientation.signs 2 0x817387a1) = box17503_13_gram530_run0 :=
  box17503_13_gram530_run0_eq

def box17503_13_gram530 : Tree 11 := .close 2 0x817387a1
private theorem box17503_13_gram530_checked : box17503_13_gram530.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram529_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram530_run (by decide +kernel)

private def box17503_13_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram529_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a2857285918475a192a19781a25184a082a021a0a98075a85187a087a285918490847183708387a175a140a1904184a082a051a8a08787a5918475a184a140a1a251a041))).map Grid.toRows)
private def box17503_13_gram531_run0 : Option (Grid 11) := box17503_13_gram531_run0Rows.map Grid.ofRows
private theorem box17503_13_gram531_run0_eq : (box17503_13_gram529_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a2857285918475a192a19781a25184a082a021a0a98075a85187a087a285918490847183708387a175a140a1904184a082a051a8a08787a5918475a184a140a1a251a041)) = box17503_13_gram531_run0 := by decide +kernel

private def box17503_13_gram531_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram531_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a2857285918475a192a19781a25184a082a021a0a98075a85187a087a285918490847183708387a175a140a1904184a082a051a8))).map Grid.toRows)
private def box17503_13_gram531_run8 : Option (Grid 11) := box17503_13_gram531_run8Rows.map Grid.ofRows
private theorem box17503_13_gram531_run8_eq : (box17503_13_gram531_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a2857285918475a192a19781a25184a082a021a0a98075a85187a087a285918490847183708387a175a140a1904184a082a051a8)) = box17503_13_gram531_run8 := by decide +kernel

private def box17503_13_gram531_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram531_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a2857285918475a192a19781a25184a082a021a0a98075a85187a087a285918490847183))).map Grid.toRows)
private def box17503_13_gram531_run16 : Option (Grid 11) := box17503_13_gram531_run16Rows.map Grid.ofRows
private theorem box17503_13_gram531_run16_eq : (box17503_13_gram531_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a2857285918475a192a19781a25184a082a021a0a98075a85187a087a285918490847183)) = box17503_13_gram531_run16 := by decide +kernel

private def box17503_13_gram531_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram531_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a2857285918475a192a19781a25184a082a021a0))).map Grid.toRows)
private def box17503_13_gram531_run24 : Option (Grid 11) := box17503_13_gram531_run24Rows.map Grid.ofRows
private theorem box17503_13_gram531_run24_eq : (box17503_13_gram531_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a2857285918475a192a19781a25184a082a021a0)) = box17503_13_gram531_run24 := by decide +kernel

private def box17503_13_gram531_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram531_run24.bind (run row17503Orientation.signs 6 0x21a7219772969276a2857285))).map Grid.toRows)
private def box17503_13_gram531_run32 : Option (Grid 11) := box17503_13_gram531_run32Rows.map Grid.ofRows
private theorem box17503_13_gram531_run32_eq : (box17503_13_gram531_run24.bind (run row17503Orientation.signs 6 0x21a7219772969276a2857285)) = box17503_13_gram531_run32 := by decide +kernel

private theorem box17503_13_gram531_run : box17503_13_gram529_right.bind (run row17503Orientation.signs 38 0x21a7219772969276a2857285918475a192a19781a25184a082a021a0a98075a85187a087a285918490847183708387a175a140a1904184a082a051a8a08787a5918475a184a140a1a251a041) = box17503_13_gram531_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x21a7219772969276a2857285918475a192a19781a25184a082a021a0a98075a85187a087a285918490847183708387a175a140a1904184a082a051a8a08787a5918475a184a140a1a251a041 box17503_13_gram531_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x21a7219772969276a2857285918475a192a19781a25184a082a021a0a98075a85187a087a285918490847183708387a175a140a1904184a082a051a8 box17503_13_gram531_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x21a7219772969276a2857285918475a192a19781a25184a082a021a0a98075a85187a087a285918490847183 box17503_13_gram531_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x21a7219772969276a2857285918475a192a19781a25184a082a021a0 box17503_13_gram531_run24_eq (box17503_13_gram531_run32_eq))))

def box17503_13_gram531 : Tree 11 := .close 38 0x21a7219772969276a2857285918475a192a19781a25184a082a021a0a98075a85187a087a285918490847183708387a175a140a1904184a082a051a8a08787a5918475a184a140a1a251a041
private theorem box17503_13_gram531_checked : box17503_13_gram531.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram529_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram531_run (by decide +kernel)

def box17503_13_gram529 : Tree 11 := .split 6 0x51a887a35183a381a0818031 1 10 (88835589508000) box17503_13_gram530 box17503_13_gram531
private theorem box17503_13_gram529_checked : box17503_13_gram529.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram527_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram529_run box17503_13_gram529_left_eq box17503_13_gram529_right_eq box17503_13_gram530_checked box17503_13_gram531_checked

def box17503_13_gram527 : Tree 11 := .split 3 0x53a8a083a381 1 8 (128102879811978) box17503_13_gram528 box17503_13_gram529
private theorem box17503_13_gram527_checked : box17503_13_gram527.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram519_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram527_run box17503_13_gram527_left_eq box17503_13_gram527_right_eq box17503_13_gram528_checked box17503_13_gram529_checked

def box17503_13_gram519 : Tree 11 := .split 1 0xa371 8 10 (-76457783358415) box17503_13_gram520 box17503_13_gram527
private theorem box17503_13_gram519_checked : box17503_13_gram519.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram513_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram519_run box17503_13_gram519_left_eq box17503_13_gram519_right_eq box17503_13_gram520_checked box17503_13_gram527_checked

def box17503_13_gram513 : Tree 11 := .split 1 0x8031 1 10 (76457783358413) box17503_13_gram514 box17503_13_gram519
theorem box17503_13_gram513_checked : box17503_13_gram513.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram512_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram513_run box17503_13_gram513_left_eq box17503_13_gram513_right_eq box17503_13_gram514_checked box17503_13_gram519_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
