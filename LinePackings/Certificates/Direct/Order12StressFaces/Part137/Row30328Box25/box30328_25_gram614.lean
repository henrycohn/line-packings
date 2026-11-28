module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

/-! # Gram checks for row 30328 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_25_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram548_right.bind (run row30328Orientation.signs 1 0x65a7))).map Grid.toRows)
private def box30328_25_gram614_run0 : Option (Grid 12) := box30328_25_gram614_run0Rows.map Grid.ofRows
private theorem box30328_25_gram614_run0_eq : (box30328_25_gram548_right.bind (run row30328Orientation.signs 1 0x65a7)) = box30328_25_gram614_run0 := by decide +kernel

private theorem box30328_25_gram614_run : box30328_25_gram548_right.bind (run row30328Orientation.signs 1 0x65a7) = box30328_25_gram614_run0 :=
  box30328_25_gram614_run0_eq

private def box30328_25_gram614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram614_run0 0 0 0 5 (163226658534249) false).map Grid.toRows)
private def box30328_25_gram614_left : Option (Grid 12) := box30328_25_gram614_leftRows.map Grid.ofRows
private theorem box30328_25_gram614_left_eq : splitChild? row30328Orientation.signs box30328_25_gram614_run0 0 0 0 5 (163226658534249) false = box30328_25_gram614_left := by decide +kernel

private def box30328_25_gram614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram614_run0 0 0 0 5 (163226658534249) true).map Grid.toRows)
private def box30328_25_gram614_right : Option (Grid 12) := box30328_25_gram614_rightRows.map Grid.ofRows
private theorem box30328_25_gram614_right_eq : splitChild? row30328Orientation.signs box30328_25_gram614_run0 0 0 0 5 (163226658534249) true = box30328_25_gram614_right := by decide +kernel

private theorem box30328_25_gram615_run : box30328_25_gram614_left.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram614_left :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram614_left

private def box30328_25_gram615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram614_left 0 0 0 7 (163226658534249) false).map Grid.toRows)
private def box30328_25_gram615_left : Option (Grid 12) := box30328_25_gram615_leftRows.map Grid.ofRows
private theorem box30328_25_gram615_left_eq : splitChild? row30328Orientation.signs box30328_25_gram614_left 0 0 0 7 (163226658534249) false = box30328_25_gram615_left := by decide +kernel

private def box30328_25_gram615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram614_left 0 0 0 7 (163226658534249) true).map Grid.toRows)
private def box30328_25_gram615_right : Option (Grid 12) := box30328_25_gram615_rightRows.map Grid.ofRows
private theorem box30328_25_gram615_right_eq : splitChild? row30328Orientation.signs box30328_25_gram614_left 0 0 0 7 (163226658534249) true = box30328_25_gram615_right := by decide +kernel

private theorem box30328_25_gram616_run : box30328_25_gram615_left.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram615_left :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram615_left

private def box30328_25_gram616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram615_left 0 0 5 7 (-88720647377406) false).map Grid.toRows)
private def box30328_25_gram616_left : Option (Grid 12) := box30328_25_gram616_leftRows.map Grid.ofRows
private theorem box30328_25_gram616_left_eq : splitChild? row30328Orientation.signs box30328_25_gram615_left 0 0 5 7 (-88720647377406) false = box30328_25_gram616_left := by decide +kernel

private def box30328_25_gram616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram615_left 0 0 5 7 (-88720647377406) true).map Grid.toRows)
private def box30328_25_gram616_right : Option (Grid 12) := box30328_25_gram616_rightRows.map Grid.ofRows
private theorem box30328_25_gram616_right_eq : splitChild? row30328Orientation.signs box30328_25_gram615_left 0 0 5 7 (-88720647377406) true = box30328_25_gram616_right := by decide +kernel

private def box30328_25_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram616_left.bind (run row30328Orientation.signs 7 0x80738765605265b7b3a7b2a6ba75))).map Grid.toRows)
private def box30328_25_gram617_run0 : Option (Grid 12) := box30328_25_gram617_run0Rows.map Grid.ofRows
private theorem box30328_25_gram617_run0_eq : (box30328_25_gram616_left.bind (run row30328Orientation.signs 7 0x80738765605265b7b3a7b2a6ba75)) = box30328_25_gram617_run0 := by decide +kernel

private theorem box30328_25_gram617_run : box30328_25_gram616_left.bind (run row30328Orientation.signs 7 0x80738765605265b7b3a7b2a6ba75) = box30328_25_gram617_run0 :=
  box30328_25_gram617_run0_eq

private def box30328_25_gram617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram617_run0 0 0 0 5 (140544712837054) false).map Grid.toRows)
private def box30328_25_gram617_left : Option (Grid 12) := box30328_25_gram617_leftRows.map Grid.ofRows
private theorem box30328_25_gram617_left_eq : splitChild? row30328Orientation.signs box30328_25_gram617_run0 0 0 0 5 (140544712837054) false = box30328_25_gram617_left := by decide +kernel

private def box30328_25_gram617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram617_run0 0 0 0 5 (140544712837054) true).map Grid.toRows)
private def box30328_25_gram617_right : Option (Grid 12) := box30328_25_gram617_rightRows.map Grid.ofRows
private theorem box30328_25_gram617_right_eq : splitChild? row30328Orientation.signs box30328_25_gram617_run0 0 0 0 5 (140544712837054) true = box30328_25_gram617_right := by decide +kernel

private def box30328_25_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram617_left.bind (run row30328Orientation.signs 2 0x82b68650))).map Grid.toRows)
private def box30328_25_gram618_run0 : Option (Grid 12) := box30328_25_gram618_run0Rows.map Grid.ofRows
private theorem box30328_25_gram618_run0_eq : (box30328_25_gram617_left.bind (run row30328Orientation.signs 2 0x82b68650)) = box30328_25_gram618_run0 := by decide +kernel

private theorem box30328_25_gram618_run : box30328_25_gram617_left.bind (run row30328Orientation.signs 2 0x82b68650) = box30328_25_gram618_run0 :=
  box30328_25_gram618_run0_eq

private def box30328_25_gram618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram618_run0 0 0 0 7 (140544712837054) false).map Grid.toRows)
private def box30328_25_gram618_left : Option (Grid 12) := box30328_25_gram618_leftRows.map Grid.ofRows
private theorem box30328_25_gram618_left_eq : splitChild? row30328Orientation.signs box30328_25_gram618_run0 0 0 0 7 (140544712837054) false = box30328_25_gram618_left := by decide +kernel

private def box30328_25_gram618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram618_run0 0 0 0 7 (140544712837054) true).map Grid.toRows)
private def box30328_25_gram618_right : Option (Grid 12) := box30328_25_gram618_rightRows.map Grid.ofRows
private theorem box30328_25_gram618_right_eq : splitChild? row30328Orientation.signs box30328_25_gram618_run0 0 0 0 7 (140544712837054) true = box30328_25_gram618_right := by decide +kernel

private def box30328_25_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram618_left.bind (run row30328Orientation.signs 21 0x85767685867587508730652060738052605263b86587b38782b686758730805263708250823063723270))).map Grid.toRows)
private def box30328_25_gram619_run0 : Option (Grid 12) := box30328_25_gram619_run0Rows.map Grid.ofRows
private theorem box30328_25_gram619_run0_eq : (box30328_25_gram618_left.bind (run row30328Orientation.signs 21 0x85767685867587508730652060738052605263b86587b38782b686758730805263708250823063723270)) = box30328_25_gram619_run0 := by decide +kernel

private theorem box30328_25_gram619_run : box30328_25_gram618_left.bind (run row30328Orientation.signs 21 0x85767685867587508730652060738052605263b86587b38782b686758730805263708250823063723270) = box30328_25_gram619_run0 :=
  box30328_25_gram619_run0_eq

def box30328_25_gram619 : Tree 12 := .close 21 0x85767685867587508730652060738052605263b86587b38782b686758730805263708250823063723270
private theorem box30328_25_gram619_checked : box30328_25_gram619.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram618_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram619_run (by decide +kernel)

private def box30328_25_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram618_right.bind (run row30328Orientation.signs 16 0x763063b8b38786758730607280528250823082b6b2a672a68073a67232707230))).map Grid.toRows)
private def box30328_25_gram620_run0 : Option (Grid 12) := box30328_25_gram620_run0Rows.map Grid.ofRows
private theorem box30328_25_gram620_run0_eq : (box30328_25_gram618_right.bind (run row30328Orientation.signs 16 0x763063b8b38786758730607280528250823082b6b2a672a68073a67232707230)) = box30328_25_gram620_run0 := by decide +kernel

private theorem box30328_25_gram620_run : box30328_25_gram618_right.bind (run row30328Orientation.signs 16 0x763063b8b38786758730607280528250823082b6b2a672a68073a67232707230) = box30328_25_gram620_run0 :=
  box30328_25_gram620_run0_eq

def box30328_25_gram620 : Tree 12 := .close 16 0x763063b8b38786758730607280528250823082b6b2a672a68073a67232707230
private theorem box30328_25_gram620_checked : box30328_25_gram620.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram618_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram620_run (by decide +kernel)

def box30328_25_gram618 : Tree 12 := .split 2 0x82b68650 0 7 (140544712837054) box30328_25_gram619 box30328_25_gram620
private theorem box30328_25_gram618_checked : box30328_25_gram618.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram617_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram618_run box30328_25_gram618_left_eq box30328_25_gram618_right_eq box30328_25_gram619_checked box30328_25_gram620_checked

private def box30328_25_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram617_right.bind (run row30328Orientation.signs 3 0x82b686506052))).map Grid.toRows)
private def box30328_25_gram621_run0 : Option (Grid 12) := box30328_25_gram621_run0Rows.map Grid.ofRows
private theorem box30328_25_gram621_run0_eq : (box30328_25_gram617_right.bind (run row30328Orientation.signs 3 0x82b686506052)) = box30328_25_gram621_run0 := by decide +kernel

private theorem box30328_25_gram621_run : box30328_25_gram617_right.bind (run row30328Orientation.signs 3 0x82b686506052) = box30328_25_gram621_run0 :=
  box30328_25_gram621_run0_eq

private def box30328_25_gram621_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram621_run0 0 0 0 7 (140544712837054) false).map Grid.toRows)
private def box30328_25_gram621_left : Option (Grid 12) := box30328_25_gram621_leftRows.map Grid.ofRows
private theorem box30328_25_gram621_left_eq : splitChild? row30328Orientation.signs box30328_25_gram621_run0 0 0 0 7 (140544712837054) false = box30328_25_gram621_left := by decide +kernel

private def box30328_25_gram621_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram621_run0 0 0 0 7 (140544712837054) true).map Grid.toRows)
private def box30328_25_gram621_right : Option (Grid 12) := box30328_25_gram621_rightRows.map Grid.ofRows
private theorem box30328_25_gram621_right_eq : splitChild? row30328Orientation.signs box30328_25_gram621_run0 0 0 0 7 (140544712837054) true = box30328_25_gram621_right := by decide +kernel

private def box30328_25_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram621_left.bind (run row30328Orientation.signs 9 0x763063b8b387867087308052825082303270))).map Grid.toRows)
private def box30328_25_gram622_run0 : Option (Grid 12) := box30328_25_gram622_run0Rows.map Grid.ofRows
private theorem box30328_25_gram622_run0_eq : (box30328_25_gram621_left.bind (run row30328Orientation.signs 9 0x763063b8b387867087308052825082303270)) = box30328_25_gram622_run0 := by decide +kernel

private theorem box30328_25_gram622_run : box30328_25_gram621_left.bind (run row30328Orientation.signs 9 0x763063b8b387867087308052825082303270) = box30328_25_gram622_run0 :=
  box30328_25_gram622_run0_eq

def box30328_25_gram622 : Tree 12 := .close 9 0x763063b8b387867087308052825082303270
private theorem box30328_25_gram622_checked : box30328_25_gram622.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram621_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram622_run (by decide +kernel)

private def box30328_25_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram621_right.bind (run row30328Orientation.signs 18 0x768586758730652060b8b052805286508250b0a7b2a68273a0738073a672a07232707230))).map Grid.toRows)
private def box30328_25_gram623_run0 : Option (Grid 12) := box30328_25_gram623_run0Rows.map Grid.ofRows
private theorem box30328_25_gram623_run0_eq : (box30328_25_gram621_right.bind (run row30328Orientation.signs 18 0x768586758730652060b8b052805286508250b0a7b2a68273a0738073a672a07232707230)) = box30328_25_gram623_run0 := by decide +kernel

private theorem box30328_25_gram623_run : box30328_25_gram621_right.bind (run row30328Orientation.signs 18 0x768586758730652060b8b052805286508250b0a7b2a68273a0738073a672a07232707230) = box30328_25_gram623_run0 :=
  box30328_25_gram623_run0_eq

def box30328_25_gram623 : Tree 12 := .close 18 0x768586758730652060b8b052805286508250b0a7b2a68273a0738073a672a07232707230
private theorem box30328_25_gram623_checked : box30328_25_gram623.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram621_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram623_run (by decide +kernel)

def box30328_25_gram621 : Tree 12 := .split 3 0x82b686506052 0 7 (140544712837054) box30328_25_gram622 box30328_25_gram623
private theorem box30328_25_gram621_checked : box30328_25_gram621.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram617_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram621_run box30328_25_gram621_left_eq box30328_25_gram621_right_eq box30328_25_gram622_checked box30328_25_gram623_checked

def box30328_25_gram617 : Tree 12 := .split 7 0x80738765605265b7b3a7b2a6ba75 0 5 (140544712837054) box30328_25_gram618 box30328_25_gram621
private theorem box30328_25_gram617_checked : box30328_25_gram617.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram616_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram617_run box30328_25_gram617_left_eq box30328_25_gram617_right_eq box30328_25_gram618_checked box30328_25_gram621_checked

private def box30328_25_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram616_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_25_gram624_run0 : Option (Grid 12) := box30328_25_gram624_run0Rows.map Grid.ofRows
private theorem box30328_25_gram624_run0_eq : (box30328_25_gram616_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_25_gram624_run0 := by decide +kernel

private theorem box30328_25_gram624_run : box30328_25_gram616_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_25_gram624_run0 :=
  box30328_25_gram624_run0_eq

def box30328_25_gram624 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_25_gram624_checked : box30328_25_gram624.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram616_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram624_run (by decide +kernel)

def box30328_25_gram616 : Tree 12 := .split 0 0x0 5 7 (-88720647377406) box30328_25_gram617 box30328_25_gram624
private theorem box30328_25_gram616_checked : box30328_25_gram616.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram615_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram616_run box30328_25_gram616_left_eq box30328_25_gram616_right_eq box30328_25_gram617_checked box30328_25_gram624_checked

private def box30328_25_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram615_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230))).map Grid.toRows)
private def box30328_25_gram625_run0 : Option (Grid 12) := box30328_25_gram625_run0Rows.map Grid.ofRows
private theorem box30328_25_gram625_run0_eq : (box30328_25_gram615_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230)) = box30328_25_gram625_run0 := by decide +kernel

private theorem box30328_25_gram625_run : box30328_25_gram615_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230) = box30328_25_gram625_run0 :=
  box30328_25_gram625_run0_eq

def box30328_25_gram625 : Tree 12 := .close 5 0x723032a7a37232707230
private theorem box30328_25_gram625_checked : box30328_25_gram625.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram615_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram625_run (by decide +kernel)

def box30328_25_gram615 : Tree 12 := .split 0 0x0 0 7 (163226658534249) box30328_25_gram616 box30328_25_gram625
private theorem box30328_25_gram615_checked : box30328_25_gram615.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram614_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram615_run box30328_25_gram615_left_eq box30328_25_gram615_right_eq box30328_25_gram616_checked box30328_25_gram625_checked

private def box30328_25_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram614_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30328_25_gram626_run0 : Option (Grid 12) := box30328_25_gram626_run0Rows.map Grid.ofRows
private theorem box30328_25_gram626_run0_eq : (box30328_25_gram614_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_25_gram626_run0 := by decide +kernel

private theorem box30328_25_gram626_run : box30328_25_gram614_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_25_gram626_run0 :=
  box30328_25_gram626_run0_eq

private def box30328_25_gram626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram626_run0 0 0 0 7 (163226658534249) false).map Grid.toRows)
private def box30328_25_gram626_left : Option (Grid 12) := box30328_25_gram626_leftRows.map Grid.ofRows
private theorem box30328_25_gram626_left_eq : splitChild? row30328Orientation.signs box30328_25_gram626_run0 0 0 0 7 (163226658534249) false = box30328_25_gram626_left := by decide +kernel

private def box30328_25_gram626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram626_run0 0 0 0 7 (163226658534249) true).map Grid.toRows)
private def box30328_25_gram626_right : Option (Grid 12) := box30328_25_gram626_rightRows.map Grid.ofRows
private theorem box30328_25_gram626_right_eq : splitChild? row30328Orientation.signs box30328_25_gram626_run0 0 0 0 7 (163226658534249) true = box30328_25_gram626_right := by decide +kernel

private def box30328_25_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram626_left.bind (run row30328Orientation.signs 1 0x3270))).map Grid.toRows)
private def box30328_25_gram627_run0 : Option (Grid 12) := box30328_25_gram627_run0Rows.map Grid.ofRows
private theorem box30328_25_gram627_run0_eq : (box30328_25_gram626_left.bind (run row30328Orientation.signs 1 0x3270)) = box30328_25_gram627_run0 := by decide +kernel

private theorem box30328_25_gram627_run : box30328_25_gram626_left.bind (run row30328Orientation.signs 1 0x3270) = box30328_25_gram627_run0 :=
  box30328_25_gram627_run0_eq

private def box30328_25_gram627_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram627_run0 0 0 5 7 (-88720647377406) false).map Grid.toRows)
private def box30328_25_gram627_left : Option (Grid 12) := box30328_25_gram627_leftRows.map Grid.ofRows
private theorem box30328_25_gram627_left_eq : splitChild? row30328Orientation.signs box30328_25_gram627_run0 0 0 5 7 (-88720647377406) false = box30328_25_gram627_left := by decide +kernel

private def box30328_25_gram627_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram627_run0 0 0 5 7 (-88720647377406) true).map Grid.toRows)
private def box30328_25_gram627_right : Option (Grid 12) := box30328_25_gram627_rightRows.map Grid.ofRows
private theorem box30328_25_gram627_right_eq : splitChild? row30328Orientation.signs box30328_25_gram627_run0 0 0 5 7 (-88720647377406) true = box30328_25_gram627_right := by decide +kernel

private def box30328_25_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram627_left.bind (run row30328Orientation.signs 9 0x867587658073605265b7b3a7b2a6ba758765))).map Grid.toRows)
private def box30328_25_gram628_run0 : Option (Grid 12) := box30328_25_gram628_run0Rows.map Grid.ofRows
private theorem box30328_25_gram628_run0_eq : (box30328_25_gram627_left.bind (run row30328Orientation.signs 9 0x867587658073605265b7b3a7b2a6ba758765)) = box30328_25_gram628_run0 := by decide +kernel

private theorem box30328_25_gram628_run : box30328_25_gram627_left.bind (run row30328Orientation.signs 9 0x867587658073605265b7b3a7b2a6ba758765) = box30328_25_gram628_run0 :=
  box30328_25_gram628_run0_eq

private def box30328_25_gram628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram628_run0 0 0 0 5 (185908604231444) false).map Grid.toRows)
private def box30328_25_gram628_left : Option (Grid 12) := box30328_25_gram628_leftRows.map Grid.ofRows
private theorem box30328_25_gram628_left_eq : splitChild? row30328Orientation.signs box30328_25_gram628_run0 0 0 0 5 (185908604231444) false = box30328_25_gram628_left := by decide +kernel

private def box30328_25_gram628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram628_run0 0 0 0 5 (185908604231444) true).map Grid.toRows)
private def box30328_25_gram628_right : Option (Grid 12) := box30328_25_gram628_rightRows.map Grid.ofRows
private theorem box30328_25_gram628_right_eq : splitChild? row30328Orientation.signs box30328_25_gram628_run0 0 0 0 5 (185908604231444) true = box30328_25_gram628_right := by decide +kernel

private def box30328_25_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram628_left.bind (run row30328Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30328_25_gram629_run0 : Option (Grid 12) := box30328_25_gram629_run0Rows.map Grid.ofRows
private theorem box30328_25_gram629_run0_eq : (box30328_25_gram628_left.bind (run row30328Orientation.signs 1 0x6052)) = box30328_25_gram629_run0 := by decide +kernel

private theorem box30328_25_gram629_run : box30328_25_gram628_left.bind (run row30328Orientation.signs 1 0x6052) = box30328_25_gram629_run0 :=
  box30328_25_gram629_run0_eq

private def box30328_25_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram629_run0 0 0 0 7 (140544712837054) false).map Grid.toRows)
private def box30328_25_gram629_left : Option (Grid 12) := box30328_25_gram629_leftRows.map Grid.ofRows
private theorem box30328_25_gram629_left_eq : splitChild? row30328Orientation.signs box30328_25_gram629_run0 0 0 0 7 (140544712837054) false = box30328_25_gram629_left := by decide +kernel

private def box30328_25_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram629_run0 0 0 0 7 (140544712837054) true).map Grid.toRows)
private def box30328_25_gram629_right : Option (Grid 12) := box30328_25_gram629_rightRows.map Grid.ofRows
private theorem box30328_25_gram629_right_eq : splitChild? row30328Orientation.signs box30328_25_gram629_run0 0 0 0 7 (140544712837054) true = box30328_25_gram629_right := by decide +kernel

private def box30328_25_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram629_left.bind (run row30328Orientation.signs 29 0x876387526370726087307630823063b882b680b6b3768675b0736073b062605232a06370652063b8a3b7b3768673607363b8b376637063723270))).map Grid.toRows)
private def box30328_25_gram630_run0 : Option (Grid 12) := box30328_25_gram630_run0Rows.map Grid.ofRows
private theorem box30328_25_gram630_run0_eq : (box30328_25_gram629_left.bind (run row30328Orientation.signs 29 0x876387526370726087307630823063b882b680b6b3768675b0736073b062605232a06370652063b8a3b7b3768673607363b8b376637063723270)) = box30328_25_gram630_run0 := by decide +kernel

private theorem box30328_25_gram630_run : box30328_25_gram629_left.bind (run row30328Orientation.signs 29 0x876387526370726087307630823063b882b680b6b3768675b0736073b062605232a06370652063b8a3b7b3768673607363b8b376637063723270) = box30328_25_gram630_run0 :=
  box30328_25_gram630_run0_eq

def box30328_25_gram630 : Tree 12 := .close 29 0x876387526370726087307630823063b882b680b6b3768675b0736073b062605232a06370652063b8a3b7b3768673607363b8b376637063723270
private theorem box30328_25_gram630_checked : box30328_25_gram630.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram629_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram630_run (by decide +kernel)

private def box30328_25_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram629_right.bind (run row30328Orientation.signs 24 0x8073805287a082a0a870a860a850a8308730a672a3728052605265a072a08250823082b6b2a6a0738073a67232707230))).map Grid.toRows)
private def box30328_25_gram631_run0 : Option (Grid 12) := box30328_25_gram631_run0Rows.map Grid.ofRows
private theorem box30328_25_gram631_run0_eq : (box30328_25_gram629_right.bind (run row30328Orientation.signs 24 0x8073805287a082a0a870a860a850a8308730a672a3728052605265a072a08250823082b6b2a6a0738073a67232707230)) = box30328_25_gram631_run0 := by decide +kernel

private theorem box30328_25_gram631_run : box30328_25_gram629_right.bind (run row30328Orientation.signs 24 0x8073805287a082a0a870a860a850a8308730a672a3728052605265a072a08250823082b6b2a6a0738073a67232707230) = box30328_25_gram631_run0 :=
  box30328_25_gram631_run0_eq

def box30328_25_gram631 : Tree 12 := .close 24 0x8073805287a082a0a870a860a850a8308730a672a3728052605265a072a08250823082b6b2a6a0738073a67232707230
private theorem box30328_25_gram631_checked : box30328_25_gram631.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram629_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram631_run (by decide +kernel)

def box30328_25_gram629 : Tree 12 := .split 1 0x6052 0 7 (140544712837054) box30328_25_gram630 box30328_25_gram631
private theorem box30328_25_gram629_checked : box30328_25_gram629.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram628_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram629_run box30328_25_gram629_left_eq box30328_25_gram629_right_eq box30328_25_gram630_checked box30328_25_gram631_checked

private def box30328_25_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram628_right.bind (run row30328Orientation.signs 32 0x6520658787656073605263a063b8a3b76587b387867587308073805282b68675876565a08250873080738052825082b6867587658073605265a082a0823087658073605265a0a8b78765605265a0a052))).map Grid.toRows)
private def box30328_25_gram632_run0 : Option (Grid 12) := box30328_25_gram632_run0Rows.map Grid.ofRows
private theorem box30328_25_gram632_run0_eq : (box30328_25_gram628_right.bind (run row30328Orientation.signs 32 0x6520658787656073605263a063b8a3b76587b387867587308073805282b68675876565a08250873080738052825082b6867587658073605265a082a0823087658073605265a0a8b78765605265a0a052)) = box30328_25_gram632_run0 := by decide +kernel

private def box30328_25_gram632_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram632_run0.bind (run row30328Orientation.signs 8 0x6520658787656073605263a063b8a3b7))).map Grid.toRows)
private def box30328_25_gram632_run32 : Option (Grid 12) := box30328_25_gram632_run32Rows.map Grid.ofRows
private theorem box30328_25_gram632_run32_eq : (box30328_25_gram632_run0.bind (run row30328Orientation.signs 8 0x6520658787656073605263a063b8a3b7)) = box30328_25_gram632_run32 := by decide +kernel

private theorem box30328_25_gram632_run : box30328_25_gram628_right.bind (run row30328Orientation.signs 40 0x6520658787656073605263a063b8a3b76587b387867587308073805282b68675876565a08250873080738052825082b6867587658073605265a082a0823087658073605265a0a8b78765605265a0a052) = box30328_25_gram632_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x6520658787656073605263a063b8a3b76587b387867587308073805282b68675876565a08250873080738052825082b6867587658073605265a082a0823087658073605265a0a8b78765605265a0a052 box30328_25_gram632_run0_eq (box30328_25_gram632_run32_eq)

def box30328_25_gram632 : Tree 12 := .close 40 0x6520658787656073605263a063b8a3b76587b387867587308073805282b68675876565a08250873080738052825082b6867587658073605265a082a0823087658073605265a0a8b78765605265a0a052
private theorem box30328_25_gram632_checked : box30328_25_gram632.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram628_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram632_run (by decide +kernel)

def box30328_25_gram628 : Tree 12 := .split 9 0x867587658073605265b7b3a7b2a6ba758765 0 5 (185908604231444) box30328_25_gram629 box30328_25_gram632
private theorem box30328_25_gram628_checked : box30328_25_gram628.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram627_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram628_run box30328_25_gram628_left_eq box30328_25_gram628_right_eq box30328_25_gram629_checked box30328_25_gram632_checked

private def box30328_25_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram627_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_25_gram633_run0 : Option (Grid 12) := box30328_25_gram633_run0Rows.map Grid.ofRows
private theorem box30328_25_gram633_run0_eq : (box30328_25_gram627_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_25_gram633_run0 := by decide +kernel

private theorem box30328_25_gram633_run : box30328_25_gram627_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_25_gram633_run0 :=
  box30328_25_gram633_run0_eq

def box30328_25_gram633 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_25_gram633_checked : box30328_25_gram633.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram627_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram633_run (by decide +kernel)

def box30328_25_gram627 : Tree 12 := .split 1 0x3270 5 7 (-88720647377406) box30328_25_gram628 box30328_25_gram633
private theorem box30328_25_gram627_checked : box30328_25_gram627.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram626_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram627_run box30328_25_gram627_left_eq box30328_25_gram627_right_eq box30328_25_gram628_checked box30328_25_gram633_checked

private def box30328_25_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram626_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230))).map Grid.toRows)
private def box30328_25_gram634_run0 : Option (Grid 12) := box30328_25_gram634_run0Rows.map Grid.ofRows
private theorem box30328_25_gram634_run0_eq : (box30328_25_gram626_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230)) = box30328_25_gram634_run0 := by decide +kernel

private theorem box30328_25_gram634_run : box30328_25_gram626_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230) = box30328_25_gram634_run0 :=
  box30328_25_gram634_run0_eq

def box30328_25_gram634 : Tree 12 := .close 5 0x723032a7a37232707230
private theorem box30328_25_gram634_checked : box30328_25_gram634.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram626_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram634_run (by decide +kernel)

def box30328_25_gram626 : Tree 12 := .split 1 0xa052 0 7 (163226658534249) box30328_25_gram627 box30328_25_gram634
private theorem box30328_25_gram626_checked : box30328_25_gram626.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram614_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram626_run box30328_25_gram626_left_eq box30328_25_gram626_right_eq box30328_25_gram627_checked box30328_25_gram634_checked

def box30328_25_gram614 : Tree 12 := .split 1 0x65a7 0 5 (163226658534249) box30328_25_gram615 box30328_25_gram626
theorem box30328_25_gram614_checked : box30328_25_gram614.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram548_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram614_run box30328_25_gram614_left_eq box30328_25_gram614_right_eq box30328_25_gram615_checked box30328_25_gram626_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
