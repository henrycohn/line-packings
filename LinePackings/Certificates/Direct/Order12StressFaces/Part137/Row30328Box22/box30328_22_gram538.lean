module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.Bounds

/-! # Gram checks for row 30328 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_22_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram472_right.bind (run row30328Orientation.signs 1 0x65a7))).map Grid.toRows)
private def box30328_22_gram538_run0 : Option (Grid 12) := box30328_22_gram538_run0Rows.map Grid.ofRows
private theorem box30328_22_gram538_run0_eq : (box30328_22_gram472_right.bind (run row30328Orientation.signs 1 0x65a7)) = box30328_22_gram538_run0 := by decide +kernel

private theorem box30328_22_gram538_run : box30328_22_gram472_right.bind (run row30328Orientation.signs 1 0x65a7) = box30328_22_gram538_run0 :=
  box30328_22_gram538_run0_eq

private def box30328_22_gram538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram538_run0 0 0 0 5 (162401289652454) false).map Grid.toRows)
private def box30328_22_gram538_left : Option (Grid 12) := box30328_22_gram538_leftRows.map Grid.ofRows
private theorem box30328_22_gram538_left_eq : splitChild? row30328Orientation.signs box30328_22_gram538_run0 0 0 0 5 (162401289652454) false = box30328_22_gram538_left := by decide +kernel

private def box30328_22_gram538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram538_run0 0 0 0 5 (162401289652454) true).map Grid.toRows)
private def box30328_22_gram538_right : Option (Grid 12) := box30328_22_gram538_rightRows.map Grid.ofRows
private theorem box30328_22_gram538_right_eq : splitChild? row30328Orientation.signs box30328_22_gram538_run0 0 0 0 5 (162401289652454) true = box30328_22_gram538_right := by decide +kernel

private theorem box30328_22_gram539_run : box30328_22_gram538_left.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram538_left :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram538_left

private def box30328_22_gram539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram538_left 0 0 0 7 (162401289652454) false).map Grid.toRows)
private def box30328_22_gram539_left : Option (Grid 12) := box30328_22_gram539_leftRows.map Grid.ofRows
private theorem box30328_22_gram539_left_eq : splitChild? row30328Orientation.signs box30328_22_gram538_left 0 0 0 7 (162401289652454) false = box30328_22_gram539_left := by decide +kernel

private def box30328_22_gram539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram538_left 0 0 0 7 (162401289652454) true).map Grid.toRows)
private def box30328_22_gram539_right : Option (Grid 12) := box30328_22_gram539_rightRows.map Grid.ofRows
private theorem box30328_22_gram539_right_eq : splitChild? row30328Orientation.signs box30328_22_gram538_left 0 0 0 7 (162401289652454) true = box30328_22_gram539_right := by decide +kernel

private theorem box30328_22_gram540_run : box30328_22_gram539_left.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram539_left :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram539_left

private def box30328_22_gram540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram539_left 0 0 5 7 (-86072190764855) false).map Grid.toRows)
private def box30328_22_gram540_left : Option (Grid 12) := box30328_22_gram540_leftRows.map Grid.ofRows
private theorem box30328_22_gram540_left_eq : splitChild? row30328Orientation.signs box30328_22_gram539_left 0 0 5 7 (-86072190764855) false = box30328_22_gram540_left := by decide +kernel

private def box30328_22_gram540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram539_left 0 0 5 7 (-86072190764855) true).map Grid.toRows)
private def box30328_22_gram540_right : Option (Grid 12) := box30328_22_gram540_rightRows.map Grid.ofRows
private theorem box30328_22_gram540_right_eq : splitChild? row30328Orientation.signs box30328_22_gram539_left 0 0 5 7 (-86072190764855) true = box30328_22_gram540_right := by decide +kernel

private def box30328_22_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram540_left.bind (run row30328Orientation.signs 9 0xb2a672a680736052a6b765b7b3a787b5ba75))).map Grid.toRows)
private def box30328_22_gram541_run0 : Option (Grid 12) := box30328_22_gram541_run0Rows.map Grid.ofRows
private theorem box30328_22_gram541_run0_eq : (box30328_22_gram540_left.bind (run row30328Orientation.signs 9 0xb2a672a680736052a6b765b7b3a787b5ba75)) = box30328_22_gram541_run0 := by decide +kernel

private theorem box30328_22_gram541_run : box30328_22_gram540_left.bind (run row30328Orientation.signs 9 0xb2a672a680736052a6b765b7b3a787b5ba75) = box30328_22_gram541_run0 :=
  box30328_22_gram541_run0_eq

private def box30328_22_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram541_run0 0 0 0 5 (139583736444561) false).map Grid.toRows)
private def box30328_22_gram541_left : Option (Grid 12) := box30328_22_gram541_leftRows.map Grid.ofRows
private theorem box30328_22_gram541_left_eq : splitChild? row30328Orientation.signs box30328_22_gram541_run0 0 0 0 5 (139583736444561) false = box30328_22_gram541_left := by decide +kernel

private def box30328_22_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram541_run0 0 0 0 5 (139583736444561) true).map Grid.toRows)
private def box30328_22_gram541_right : Option (Grid 12) := box30328_22_gram541_rightRows.map Grid.ofRows
private theorem box30328_22_gram541_right_eq : splitChild? row30328Orientation.signs box30328_22_gram541_run0 0 0 0 5 (139583736444561) true = box30328_22_gram541_right := by decide +kernel

private def box30328_22_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram541_left.bind (run row30328Orientation.signs 2 0x82b68650))).map Grid.toRows)
private def box30328_22_gram542_run0 : Option (Grid 12) := box30328_22_gram542_run0Rows.map Grid.ofRows
private theorem box30328_22_gram542_run0_eq : (box30328_22_gram541_left.bind (run row30328Orientation.signs 2 0x82b68650)) = box30328_22_gram542_run0 := by decide +kernel

private theorem box30328_22_gram542_run : box30328_22_gram541_left.bind (run row30328Orientation.signs 2 0x82b68650) = box30328_22_gram542_run0 :=
  box30328_22_gram542_run0_eq

private def box30328_22_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram542_run0 0 0 0 7 (139583736444561) false).map Grid.toRows)
private def box30328_22_gram542_left : Option (Grid 12) := box30328_22_gram542_leftRows.map Grid.ofRows
private theorem box30328_22_gram542_left_eq : splitChild? row30328Orientation.signs box30328_22_gram542_run0 0 0 0 7 (139583736444561) false = box30328_22_gram542_left := by decide +kernel

private def box30328_22_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram542_run0 0 0 0 7 (139583736444561) true).map Grid.toRows)
private def box30328_22_gram542_right : Option (Grid 12) := box30328_22_gram542_rightRows.map Grid.ofRows
private theorem box30328_22_gram542_right_eq : splitChild? row30328Orientation.signs box30328_22_gram542_run0 0 0 0 7 (139583736444561) true = box30328_22_gram542_right := by decide +kernel

private def box30328_22_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram542_left.bind (run row30328Orientation.signs 22 0x60526570763063b86587b387867560736052873063b86587b387867580528250873080526370823063723270))).map Grid.toRows)
private def box30328_22_gram543_run0 : Option (Grid 12) := box30328_22_gram543_run0Rows.map Grid.ofRows
private theorem box30328_22_gram543_run0_eq : (box30328_22_gram542_left.bind (run row30328Orientation.signs 22 0x60526570763063b86587b387867560736052873063b86587b387867580528250873080526370823063723270)) = box30328_22_gram543_run0 := by decide +kernel

private theorem box30328_22_gram543_run : box30328_22_gram542_left.bind (run row30328Orientation.signs 22 0x60526570763063b86587b387867560736052873063b86587b387867580528250873080526370823063723270) = box30328_22_gram543_run0 :=
  box30328_22_gram543_run0_eq

def box30328_22_gram543 : Tree 12 := .close 22 0x60526570763063b86587b387867560736052873063b86587b387867580528250873080526370823063723270
private theorem box30328_22_gram543_checked : box30328_22_gram543.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram542_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram543_run (by decide +kernel)

private def box30328_22_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram542_right.bind (run row30328Orientation.signs 22 0x85208276768586758730652060b8b052805272a0865082508230b0a782b6b2a6a0738073a672a07232707230))).map Grid.toRows)
private def box30328_22_gram544_run0 : Option (Grid 12) := box30328_22_gram544_run0Rows.map Grid.ofRows
private theorem box30328_22_gram544_run0_eq : (box30328_22_gram542_right.bind (run row30328Orientation.signs 22 0x85208276768586758730652060b8b052805272a0865082508230b0a782b6b2a6a0738073a672a07232707230)) = box30328_22_gram544_run0 := by decide +kernel

private theorem box30328_22_gram544_run : box30328_22_gram542_right.bind (run row30328Orientation.signs 22 0x85208276768586758730652060b8b052805272a0865082508230b0a782b6b2a6a0738073a672a07232707230) = box30328_22_gram544_run0 :=
  box30328_22_gram544_run0_eq

def box30328_22_gram544 : Tree 12 := .close 22 0x85208276768586758730652060b8b052805272a0865082508230b0a782b6b2a6a0738073a672a07232707230
private theorem box30328_22_gram544_checked : box30328_22_gram544.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram542_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram544_run (by decide +kernel)

def box30328_22_gram542 : Tree 12 := .split 2 0x82b68650 0 7 (139583736444561) box30328_22_gram543 box30328_22_gram544
private theorem box30328_22_gram542_checked : box30328_22_gram542.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram541_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram542_run box30328_22_gram542_left_eq box30328_22_gram542_right_eq box30328_22_gram543_checked box30328_22_gram544_checked

private def box30328_22_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram541_right.bind (run row30328Orientation.signs 3 0x82b686506052))).map Grid.toRows)
private def box30328_22_gram545_run0 : Option (Grid 12) := box30328_22_gram545_run0Rows.map Grid.ofRows
private theorem box30328_22_gram545_run0_eq : (box30328_22_gram541_right.bind (run row30328Orientation.signs 3 0x82b686506052)) = box30328_22_gram545_run0 := by decide +kernel

private theorem box30328_22_gram545_run : box30328_22_gram541_right.bind (run row30328Orientation.signs 3 0x82b686506052) = box30328_22_gram545_run0 :=
  box30328_22_gram545_run0_eq

private def box30328_22_gram545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram545_run0 0 0 0 7 (139583736444561) false).map Grid.toRows)
private def box30328_22_gram545_left : Option (Grid 12) := box30328_22_gram545_leftRows.map Grid.ofRows
private theorem box30328_22_gram545_left_eq : splitChild? row30328Orientation.signs box30328_22_gram545_run0 0 0 0 7 (139583736444561) false = box30328_22_gram545_left := by decide +kernel

private def box30328_22_gram545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram545_run0 0 0 0 7 (139583736444561) true).map Grid.toRows)
private def box30328_22_gram545_right : Option (Grid 12) := box30328_22_gram545_rightRows.map Grid.ofRows
private theorem box30328_22_gram545_right_eq : splitChild? row30328Orientation.signs box30328_22_gram545_run0 0 0 0 7 (139583736444561) true = box30328_22_gram545_right := by decide +kernel

private def box30328_22_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram545_left.bind (run row30328Orientation.signs 7 0x763063b8b3878730805282303270))).map Grid.toRows)
private def box30328_22_gram546_run0 : Option (Grid 12) := box30328_22_gram546_run0Rows.map Grid.ofRows
private theorem box30328_22_gram546_run0_eq : (box30328_22_gram545_left.bind (run row30328Orientation.signs 7 0x763063b8b3878730805282303270)) = box30328_22_gram546_run0 := by decide +kernel

private theorem box30328_22_gram546_run : box30328_22_gram545_left.bind (run row30328Orientation.signs 7 0x763063b8b3878730805282303270) = box30328_22_gram546_run0 :=
  box30328_22_gram546_run0_eq

def box30328_22_gram546 : Tree 12 := .close 7 0x763063b8b3878730805282303270
private theorem box30328_22_gram546_checked : box30328_22_gram546.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram545_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram546_run (by decide +kernel)

private def box30328_22_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram545_right.bind (run row30328Orientation.signs 11 0xb87387308052825082b6b2a682738073a67232707230))).map Grid.toRows)
private def box30328_22_gram547_run0 : Option (Grid 12) := box30328_22_gram547_run0Rows.map Grid.ofRows
private theorem box30328_22_gram547_run0_eq : (box30328_22_gram545_right.bind (run row30328Orientation.signs 11 0xb87387308052825082b6b2a682738073a67232707230)) = box30328_22_gram547_run0 := by decide +kernel

private theorem box30328_22_gram547_run : box30328_22_gram545_right.bind (run row30328Orientation.signs 11 0xb87387308052825082b6b2a682738073a67232707230) = box30328_22_gram547_run0 :=
  box30328_22_gram547_run0_eq

def box30328_22_gram547 : Tree 12 := .close 11 0xb87387308052825082b6b2a682738073a67232707230
private theorem box30328_22_gram547_checked : box30328_22_gram547.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram545_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram547_run (by decide +kernel)

def box30328_22_gram545 : Tree 12 := .split 3 0x82b686506052 0 7 (139583736444561) box30328_22_gram546 box30328_22_gram547
private theorem box30328_22_gram545_checked : box30328_22_gram545.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram541_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram545_run box30328_22_gram545_left_eq box30328_22_gram545_right_eq box30328_22_gram546_checked box30328_22_gram547_checked

def box30328_22_gram541 : Tree 12 := .split 9 0xb2a672a680736052a6b765b7b3a787b5ba75 0 5 (139583736444561) box30328_22_gram542 box30328_22_gram545
private theorem box30328_22_gram541_checked : box30328_22_gram541.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram540_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram541_run box30328_22_gram541_left_eq box30328_22_gram541_right_eq box30328_22_gram542_checked box30328_22_gram545_checked

private def box30328_22_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram540_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_22_gram548_run0 : Option (Grid 12) := box30328_22_gram548_run0Rows.map Grid.ofRows
private theorem box30328_22_gram548_run0_eq : (box30328_22_gram540_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_22_gram548_run0 := by decide +kernel

private theorem box30328_22_gram548_run : box30328_22_gram540_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_22_gram548_run0 :=
  box30328_22_gram548_run0_eq

def box30328_22_gram548 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_22_gram548_checked : box30328_22_gram548.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram540_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram548_run (by decide +kernel)

def box30328_22_gram540 : Tree 12 := .split 0 0x0 5 7 (-86072190764855) box30328_22_gram541 box30328_22_gram548
private theorem box30328_22_gram540_checked : box30328_22_gram540.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram539_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram540_run box30328_22_gram540_left_eq box30328_22_gram540_right_eq box30328_22_gram541_checked box30328_22_gram548_checked

private def box30328_22_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram539_right.bind (run row30328Orientation.signs 7 0x723032a772a6a672a37232707230))).map Grid.toRows)
private def box30328_22_gram549_run0 : Option (Grid 12) := box30328_22_gram549_run0Rows.map Grid.ofRows
private theorem box30328_22_gram549_run0_eq : (box30328_22_gram539_right.bind (run row30328Orientation.signs 7 0x723032a772a6a672a37232707230)) = box30328_22_gram549_run0 := by decide +kernel

private theorem box30328_22_gram549_run : box30328_22_gram539_right.bind (run row30328Orientation.signs 7 0x723032a772a6a672a37232707230) = box30328_22_gram549_run0 :=
  box30328_22_gram549_run0_eq

def box30328_22_gram549 : Tree 12 := .close 7 0x723032a772a6a672a37232707230
private theorem box30328_22_gram549_checked : box30328_22_gram549.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram539_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram549_run (by decide +kernel)

def box30328_22_gram539 : Tree 12 := .split 0 0x0 0 7 (162401289652454) box30328_22_gram540 box30328_22_gram549
private theorem box30328_22_gram539_checked : box30328_22_gram539.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram538_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram539_run box30328_22_gram539_left_eq box30328_22_gram539_right_eq box30328_22_gram540_checked box30328_22_gram549_checked

private def box30328_22_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram538_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30328_22_gram550_run0 : Option (Grid 12) := box30328_22_gram550_run0Rows.map Grid.ofRows
private theorem box30328_22_gram550_run0_eq : (box30328_22_gram538_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_22_gram550_run0 := by decide +kernel

private theorem box30328_22_gram550_run : box30328_22_gram538_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_22_gram550_run0 :=
  box30328_22_gram550_run0_eq

private def box30328_22_gram550_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram550_run0 0 0 0 7 (162401289652454) false).map Grid.toRows)
private def box30328_22_gram550_left : Option (Grid 12) := box30328_22_gram550_leftRows.map Grid.ofRows
private theorem box30328_22_gram550_left_eq : splitChild? row30328Orientation.signs box30328_22_gram550_run0 0 0 0 7 (162401289652454) false = box30328_22_gram550_left := by decide +kernel

private def box30328_22_gram550_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram550_run0 0 0 0 7 (162401289652454) true).map Grid.toRows)
private def box30328_22_gram550_right : Option (Grid 12) := box30328_22_gram550_rightRows.map Grid.ofRows
private theorem box30328_22_gram550_right_eq : splitChild? row30328Orientation.signs box30328_22_gram550_run0 0 0 0 7 (162401289652454) true = box30328_22_gram550_right := by decide +kernel

private theorem box30328_22_gram551_run : box30328_22_gram550_left.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram550_left :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram550_left

private def box30328_22_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram550_left 0 0 5 7 (-86072190764855) false).map Grid.toRows)
private def box30328_22_gram551_left : Option (Grid 12) := box30328_22_gram551_leftRows.map Grid.ofRows
private theorem box30328_22_gram551_left_eq : splitChild? row30328Orientation.signs box30328_22_gram550_left 0 0 5 7 (-86072190764855) false = box30328_22_gram551_left := by decide +kernel

private def box30328_22_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram550_left 0 0 5 7 (-86072190764855) true).map Grid.toRows)
private def box30328_22_gram551_right : Option (Grid 12) := box30328_22_gram551_rightRows.map Grid.ofRows
private theorem box30328_22_gram551_right_eq : splitChild? row30328Orientation.signs box30328_22_gram550_left 0 0 5 7 (-86072190764855) true = box30328_22_gram551_right := by decide +kernel

private def box30328_22_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram551_left.bind (run row30328Orientation.signs 11 0x3270b2a672a6867580736052a6b765b7b3a787b5ba75))).map Grid.toRows)
private def box30328_22_gram552_run0 : Option (Grid 12) := box30328_22_gram552_run0Rows.map Grid.ofRows
private theorem box30328_22_gram552_run0_eq : (box30328_22_gram551_left.bind (run row30328Orientation.signs 11 0x3270b2a672a6867580736052a6b765b7b3a787b5ba75)) = box30328_22_gram552_run0 := by decide +kernel

private theorem box30328_22_gram552_run : box30328_22_gram551_left.bind (run row30328Orientation.signs 11 0x3270b2a672a6867580736052a6b765b7b3a787b5ba75) = box30328_22_gram552_run0 :=
  box30328_22_gram552_run0_eq

private def box30328_22_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram552_run0 0 0 0 5 (185218842860347) false).map Grid.toRows)
private def box30328_22_gram552_left : Option (Grid 12) := box30328_22_gram552_leftRows.map Grid.ofRows
private theorem box30328_22_gram552_left_eq : splitChild? row30328Orientation.signs box30328_22_gram552_run0 0 0 0 5 (185218842860347) false = box30328_22_gram552_left := by decide +kernel

private def box30328_22_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram552_run0 0 0 0 5 (185218842860347) true).map Grid.toRows)
private def box30328_22_gram552_right : Option (Grid 12) := box30328_22_gram552_rightRows.map Grid.ofRows
private theorem box30328_22_gram552_right_eq : splitChild? row30328Orientation.signs box30328_22_gram552_run0 0 0 0 5 (185218842860347) true = box30328_22_gram552_right := by decide +kernel

private def box30328_22_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram552_left.bind (run row30328Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30328_22_gram553_run0 : Option (Grid 12) := box30328_22_gram553_run0Rows.map Grid.ofRows
private theorem box30328_22_gram553_run0_eq : (box30328_22_gram552_left.bind (run row30328Orientation.signs 1 0x6052)) = box30328_22_gram553_run0 := by decide +kernel

private theorem box30328_22_gram553_run : box30328_22_gram552_left.bind (run row30328Orientation.signs 1 0x6052) = box30328_22_gram553_run0 :=
  box30328_22_gram553_run0_eq

private def box30328_22_gram553_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram553_run0 0 0 0 7 (139583736444561) false).map Grid.toRows)
private def box30328_22_gram553_left : Option (Grid 12) := box30328_22_gram553_leftRows.map Grid.ofRows
private theorem box30328_22_gram553_left_eq : splitChild? row30328Orientation.signs box30328_22_gram553_run0 0 0 0 7 (139583736444561) false = box30328_22_gram553_left := by decide +kernel

private def box30328_22_gram553_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram553_run0 0 0 0 7 (139583736444561) true).map Grid.toRows)
private def box30328_22_gram553_right : Option (Grid 12) := box30328_22_gram553_rightRows.map Grid.ofRows
private theorem box30328_22_gram553_right_eq : splitChild? row30328Orientation.signs box30328_22_gram553_run0 0 0 0 7 (139583736444561) true = box30328_22_gram553_right := by decide +kernel

private def box30328_22_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram553_left.bind (run row30328Orientation.signs 28 0x20b6b086b265b065867380736073b062875260526370726076308230652063b882b6b3768673607363b8b37663703270637272a086703270))).map Grid.toRows)
private def box30328_22_gram554_run0 : Option (Grid 12) := box30328_22_gram554_run0Rows.map Grid.ofRows
private theorem box30328_22_gram554_run0_eq : (box30328_22_gram553_left.bind (run row30328Orientation.signs 28 0x20b6b086b265b065867380736073b062875260526370726076308230652063b882b6b3768673607363b8b37663703270637272a086703270)) = box30328_22_gram554_run0 := by decide +kernel

private theorem box30328_22_gram554_run : box30328_22_gram553_left.bind (run row30328Orientation.signs 28 0x20b6b086b265b065867380736073b062875260526370726076308230652063b882b6b3768673607363b8b37663703270637272a086703270) = box30328_22_gram554_run0 :=
  box30328_22_gram554_run0_eq

def box30328_22_gram554 : Tree 12 := .close 28 0x20b6b086b265b065867380736073b062875260526370726076308230652063b882b6b3768673607363b8b37663703270637272a086703270
private theorem box30328_22_gram554_checked : box30328_22_gram554.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram553_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram554_run (by decide +kernel)

private def box30328_22_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram553_right.bind (run row30328Orientation.signs 28 0x7063605265a0a6807680a8708670a850a8308730763063b8b37686758765a3728052605265a063708250823082b6a0738073637232707230))).map Grid.toRows)
private def box30328_22_gram555_run0 : Option (Grid 12) := box30328_22_gram555_run0Rows.map Grid.ofRows
private theorem box30328_22_gram555_run0_eq : (box30328_22_gram553_right.bind (run row30328Orientation.signs 28 0x7063605265a0a6807680a8708670a850a8308730763063b8b37686758765a3728052605265a063708250823082b6a0738073637232707230)) = box30328_22_gram555_run0 := by decide +kernel

private theorem box30328_22_gram555_run : box30328_22_gram553_right.bind (run row30328Orientation.signs 28 0x7063605265a0a6807680a8708670a850a8308730763063b8b37686758765a3728052605265a063708250823082b6a0738073637232707230) = box30328_22_gram555_run0 :=
  box30328_22_gram555_run0_eq

def box30328_22_gram555 : Tree 12 := .close 28 0x7063605265a0a6807680a8708670a850a8308730763063b8b37686758765a3728052605265a063708250823082b6a0738073637232707230
private theorem box30328_22_gram555_checked : box30328_22_gram555.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram553_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram555_run (by decide +kernel)

def box30328_22_gram553 : Tree 12 := .split 1 0x6052 0 7 (139583736444561) box30328_22_gram554 box30328_22_gram555
private theorem box30328_22_gram553_checked : box30328_22_gram553.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram552_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram553_run box30328_22_gram553_left_eq box30328_22_gram553_right_eq box30328_22_gram554_checked box30328_22_gram555_checked

private def box30328_22_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram552_right.bind (run row30328Orientation.signs 32 0x805282b68675825087308052825082b6867580738730805265a0825082b68675876580738052605265a0825082b68675876580738052605265a0605265a0825082b6867587658073605265a082a08230a8b787658073605265a08765605265a0a052))).map Grid.toRows)
private def box30328_22_gram556_run0 : Option (Grid 12) := box30328_22_gram556_run0Rows.map Grid.ofRows
private theorem box30328_22_gram556_run0_eq : (box30328_22_gram552_right.bind (run row30328Orientation.signs 32 0x805282b68675825087308052825082b6867580738730805265a0825082b68675876580738052605265a0825082b68675876580738052605265a0605265a0825082b6867587658073605265a082a08230a8b787658073605265a08765605265a0a052)) = box30328_22_gram556_run0 := by decide +kernel

private def box30328_22_gram556_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram556_run0.bind (run row30328Orientation.signs 17 0x805282b68675825087308052825082b6867580738730805265a0825082b686758765))).map Grid.toRows)
private def box30328_22_gram556_run32 : Option (Grid 12) := box30328_22_gram556_run32Rows.map Grid.ofRows
private theorem box30328_22_gram556_run32_eq : (box30328_22_gram556_run0.bind (run row30328Orientation.signs 17 0x805282b68675825087308052825082b6867580738730805265a0825082b686758765)) = box30328_22_gram556_run32 := by decide +kernel

private theorem box30328_22_gram556_run : box30328_22_gram552_right.bind (run row30328Orientation.signs 49 0x805282b68675825087308052825082b6867580738730805265a0825082b68675876580738052605265a0825082b68675876580738052605265a0605265a0825082b6867587658073605265a082a08230a8b787658073605265a08765605265a0a052) = box30328_22_gram556_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x805282b68675825087308052825082b6867580738730805265a0825082b68675876580738052605265a0825082b68675876580738052605265a0605265a0825082b6867587658073605265a082a08230a8b787658073605265a08765605265a0a052 box30328_22_gram556_run0_eq (box30328_22_gram556_run32_eq)

private def box30328_22_gram556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram556_run32 0 0 0 7 (139583736444561) false).map Grid.toRows)
private def box30328_22_gram556_left : Option (Grid 12) := box30328_22_gram556_leftRows.map Grid.ofRows
private theorem box30328_22_gram556_left_eq : splitChild? row30328Orientation.signs box30328_22_gram556_run32 0 0 0 7 (139583736444561) false = box30328_22_gram556_left := by decide +kernel

private def box30328_22_gram556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram556_run32 0 0 0 7 (139583736444561) true).map Grid.toRows)
private def box30328_22_gram556_right : Option (Grid 12) := box30328_22_gram556_rightRows.map Grid.ofRows
private theorem box30328_22_gram556_right_eq : splitChild? row30328Orientation.signs box30328_22_gram556_run32 0 0 0 7 (139583736444561) true = box30328_22_gram556_right := by decide +kernel

private def box30328_22_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram556_left.bind (run row30328Orientation.signs 32 0x7653538263725362653253a082a032a0532063b8a3b76587b38782767285a08586758052a832873232a082b6b2a6a875a873a672a37272a032a08670a3708730))).map Grid.toRows)
private def box30328_22_gram557_run0 : Option (Grid 12) := box30328_22_gram557_run0Rows.map Grid.ofRows
private theorem box30328_22_gram557_run0_eq : (box30328_22_gram556_left.bind (run row30328Orientation.signs 32 0x7653538263725362653253a082a032a0532063b8a3b76587b38782767285a08586758052a832873232a082b6b2a6a875a873a672a37272a032a08670a3708730)) = box30328_22_gram557_run0 := by decide +kernel

private theorem box30328_22_gram557_run : box30328_22_gram556_left.bind (run row30328Orientation.signs 32 0x7653538263725362653253a082a032a0532063b8a3b76587b38782767285a08586758052a832873232a082b6b2a6a875a873a672a37272a032a08670a3708730) = box30328_22_gram557_run0 :=
  box30328_22_gram557_run0_eq

def box30328_22_gram557 : Tree 12 := .close 32 0x7653538263725362653253a082a032a0532063b8a3b76587b38782767285a08586758052a832873232a082b6b2a6a875a873a672a37272a032a08670a3708730
private theorem box30328_22_gram557_checked : box30328_22_gram557.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram556_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram557_run (by decide +kernel)

private def box30328_22_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram556_right.bind (run row30328Orientation.signs 9 0x652060b86587b076b0a560a5a07380738730))).map Grid.toRows)
private def box30328_22_gram558_run0 : Option (Grid 12) := box30328_22_gram558_run0Rows.map Grid.ofRows
private theorem box30328_22_gram558_run0_eq : (box30328_22_gram556_right.bind (run row30328Orientation.signs 9 0x652060b86587b076b0a560a5a07380738730)) = box30328_22_gram558_run0 := by decide +kernel

private theorem box30328_22_gram558_run : box30328_22_gram556_right.bind (run row30328Orientation.signs 9 0x652060b86587b076b0a560a5a07380738730) = box30328_22_gram558_run0 :=
  box30328_22_gram558_run0_eq

def box30328_22_gram558 : Tree 12 := .close 9 0x652060b86587b076b0a560a5a07380738730
private theorem box30328_22_gram558_checked : box30328_22_gram558.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram556_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram558_run (by decide +kernel)

def box30328_22_gram556 : Tree 12 := .split 49 0x805282b68675825087308052825082b6867580738730805265a0825082b68675876580738052605265a0825082b68675876580738052605265a0605265a0825082b6867587658073605265a082a08230a8b787658073605265a08765605265a0a052 0 7 (139583736444561) box30328_22_gram557 box30328_22_gram558
private theorem box30328_22_gram556_checked : box30328_22_gram556.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram552_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram556_run box30328_22_gram556_left_eq box30328_22_gram556_right_eq box30328_22_gram557_checked box30328_22_gram558_checked

def box30328_22_gram552 : Tree 12 := .split 11 0x3270b2a672a6867580736052a6b765b7b3a787b5ba75 0 5 (185218842860347) box30328_22_gram553 box30328_22_gram556
private theorem box30328_22_gram552_checked : box30328_22_gram552.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram551_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram552_run box30328_22_gram552_left_eq box30328_22_gram552_right_eq box30328_22_gram553_checked box30328_22_gram556_checked

private def box30328_22_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram551_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_22_gram559_run0 : Option (Grid 12) := box30328_22_gram559_run0Rows.map Grid.ofRows
private theorem box30328_22_gram559_run0_eq : (box30328_22_gram551_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_22_gram559_run0 := by decide +kernel

private theorem box30328_22_gram559_run : box30328_22_gram551_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_22_gram559_run0 :=
  box30328_22_gram559_run0_eq

def box30328_22_gram559 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_22_gram559_checked : box30328_22_gram559.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram551_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram559_run (by decide +kernel)

def box30328_22_gram551 : Tree 12 := .split 0 0x0 5 7 (-86072190764855) box30328_22_gram552 box30328_22_gram559
private theorem box30328_22_gram551_checked : box30328_22_gram551.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram550_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram551_run box30328_22_gram551_left_eq box30328_22_gram551_right_eq box30328_22_gram552_checked box30328_22_gram559_checked

private def box30328_22_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram550_right.bind (run row30328Orientation.signs 7 0x723032a772a6a672a37232707230))).map Grid.toRows)
private def box30328_22_gram560_run0 : Option (Grid 12) := box30328_22_gram560_run0Rows.map Grid.ofRows
private theorem box30328_22_gram560_run0_eq : (box30328_22_gram550_right.bind (run row30328Orientation.signs 7 0x723032a772a6a672a37232707230)) = box30328_22_gram560_run0 := by decide +kernel

private theorem box30328_22_gram560_run : box30328_22_gram550_right.bind (run row30328Orientation.signs 7 0x723032a772a6a672a37232707230) = box30328_22_gram560_run0 :=
  box30328_22_gram560_run0_eq

def box30328_22_gram560 : Tree 12 := .close 7 0x723032a772a6a672a37232707230
private theorem box30328_22_gram560_checked : box30328_22_gram560.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram550_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram560_run (by decide +kernel)

def box30328_22_gram550 : Tree 12 := .split 1 0xa052 0 7 (162401289652454) box30328_22_gram551 box30328_22_gram560
private theorem box30328_22_gram550_checked : box30328_22_gram550.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram538_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram550_run box30328_22_gram550_left_eq box30328_22_gram550_right_eq box30328_22_gram551_checked box30328_22_gram560_checked

def box30328_22_gram538 : Tree 12 := .split 1 0x65a7 0 5 (162401289652454) box30328_22_gram539 box30328_22_gram550
theorem box30328_22_gram538_checked : box30328_22_gram538.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram472_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram538_run box30328_22_gram538_left_eq box30328_22_gram538_right_eq box30328_22_gram539_checked box30328_22_gram550_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
