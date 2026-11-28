module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

/-! # Gram checks for row 36647 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_9_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram549_right.bind (run row36647Orientation.signs 1 0x6194))).map Grid.toRows)
private def box36647_9_gram613_run0 : Option (Grid 11) := box36647_9_gram613_run0Rows.map Grid.ofRows
private theorem box36647_9_gram613_run0_eq : (box36647_9_gram549_right.bind (run row36647Orientation.signs 1 0x6194)) = box36647_9_gram613_run0 := by decide +kernel

private theorem box36647_9_gram613_run : box36647_9_gram549_right.bind (run row36647Orientation.signs 1 0x6194) = box36647_9_gram613_run0 :=
  box36647_9_gram613_run0_eq

private def box36647_9_gram613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram613_run0 0 0 5 6 (47626367285479) false).map Grid.toRows)
private def box36647_9_gram613_left : Option (Grid 11) := box36647_9_gram613_leftRows.map Grid.ofRows
private theorem box36647_9_gram613_left_eq : splitChild? row36647Orientation.signs box36647_9_gram613_run0 0 0 5 6 (47626367285479) false = box36647_9_gram613_left := by decide +kernel

private def box36647_9_gram613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram613_run0 0 0 5 6 (47626367285479) true).map Grid.toRows)
private def box36647_9_gram613_right : Option (Grid 11) := box36647_9_gram613_rightRows.map Grid.ofRows
private theorem box36647_9_gram613_right_eq : splitChild? row36647Orientation.signs box36647_9_gram613_run0 0 0 5 6 (47626367285479) true = box36647_9_gram613_right := by decide +kernel

private def box36647_9_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram613_left.bind (run row36647Orientation.signs 2 0xa26561a5))).map Grid.toRows)
private def box36647_9_gram614_run0 : Option (Grid 11) := box36647_9_gram614_run0Rows.map Grid.ofRows
private theorem box36647_9_gram614_run0_eq : (box36647_9_gram613_left.bind (run row36647Orientation.signs 2 0xa26561a5)) = box36647_9_gram614_run0 := by decide +kernel

private theorem box36647_9_gram614_run : box36647_9_gram613_left.bind (run row36647Orientation.signs 2 0xa26561a5) = box36647_9_gram614_run0 :=
  box36647_9_gram614_run0_eq

private def box36647_9_gram614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram614_run0 0 0 4 5 (123071375937892) false).map Grid.toRows)
private def box36647_9_gram614_left : Option (Grid 11) := box36647_9_gram614_leftRows.map Grid.ofRows
private theorem box36647_9_gram614_left_eq : splitChild? row36647Orientation.signs box36647_9_gram614_run0 0 0 4 5 (123071375937892) false = box36647_9_gram614_left := by decide +kernel

private def box36647_9_gram614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram614_run0 0 0 4 5 (123071375937892) true).map Grid.toRows)
private def box36647_9_gram614_right : Option (Grid 11) := box36647_9_gram614_rightRows.map Grid.ofRows
private theorem box36647_9_gram614_right_eq : splitChild? row36647Orientation.signs box36647_9_gram614_run0 0 0 4 5 (123071375937892) true = box36647_9_gram614_right := by decide +kernel

private def box36647_9_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram614_left.bind (run row36647Orientation.signs 4 0x61949164615465a2))).map Grid.toRows)
private def box36647_9_gram615_run0 : Option (Grid 11) := box36647_9_gram615_run0Rows.map Grid.ofRows
private theorem box36647_9_gram615_run0_eq : (box36647_9_gram614_left.bind (run row36647Orientation.signs 4 0x61949164615465a2)) = box36647_9_gram615_run0 := by decide +kernel

private theorem box36647_9_gram615_run : box36647_9_gram614_left.bind (run row36647Orientation.signs 4 0x61949164615465a2) = box36647_9_gram615_run0 :=
  box36647_9_gram615_run0_eq

def box36647_9_gram615 : Tree 11 := .close 4 0x61949164615465a2
private theorem box36647_9_gram615_checked : box36647_9_gram615.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram614_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram615_run (by decide +kernel)

private def box36647_9_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram614_right.bind (run row36647Orientation.signs 4 0x61949164615465a2))).map Grid.toRows)
private def box36647_9_gram616_run0 : Option (Grid 11) := box36647_9_gram616_run0Rows.map Grid.ofRows
private theorem box36647_9_gram616_run0_eq : (box36647_9_gram614_right.bind (run row36647Orientation.signs 4 0x61949164615465a2)) = box36647_9_gram616_run0 := by decide +kernel

private theorem box36647_9_gram616_run : box36647_9_gram614_right.bind (run row36647Orientation.signs 4 0x61949164615465a2) = box36647_9_gram616_run0 :=
  box36647_9_gram616_run0_eq

def box36647_9_gram616 : Tree 11 := .close 4 0x61949164615465a2
private theorem box36647_9_gram616_checked : box36647_9_gram616.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram614_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram616_run (by decide +kernel)

def box36647_9_gram614 : Tree 11 := .split 2 0xa26561a5 4 5 (123071375937892) box36647_9_gram615 box36647_9_gram616
private theorem box36647_9_gram614_checked : box36647_9_gram614.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram613_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram614_run box36647_9_gram614_left_eq box36647_9_gram614_right_eq box36647_9_gram615_checked box36647_9_gram616_checked

private def box36647_9_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram613_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_9_gram617_run0 : Option (Grid 11) := box36647_9_gram617_run0Rows.map Grid.ofRows
private theorem box36647_9_gram617_run0_eq : (box36647_9_gram613_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_9_gram617_run0 := by decide +kernel

private theorem box36647_9_gram617_run : box36647_9_gram613_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_9_gram617_run0 :=
  box36647_9_gram617_run0_eq

private def box36647_9_gram617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram617_run0 0 0 4 5 (123071375937892) false).map Grid.toRows)
private def box36647_9_gram617_left : Option (Grid 11) := box36647_9_gram617_leftRows.map Grid.ofRows
private theorem box36647_9_gram617_left_eq : splitChild? row36647Orientation.signs box36647_9_gram617_run0 0 0 4 5 (123071375937892) false = box36647_9_gram617_left := by decide +kernel

private def box36647_9_gram617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram617_run0 0 0 4 5 (123071375937892) true).map Grid.toRows)
private def box36647_9_gram617_right : Option (Grid 11) := box36647_9_gram617_rightRows.map Grid.ofRows
private theorem box36647_9_gram617_right_eq : splitChild? row36647Orientation.signs box36647_9_gram617_run0 0 0 4 5 (123071375937892) true = box36647_9_gram617_right := by decide +kernel

private def box36647_9_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram617_left.bind (run row36647Orientation.signs 7 0x425121a6615242a621a661949154))).map Grid.toRows)
private def box36647_9_gram618_run0 : Option (Grid 11) := box36647_9_gram618_run0Rows.map Grid.ofRows
private theorem box36647_9_gram618_run0_eq : (box36647_9_gram617_left.bind (run row36647Orientation.signs 7 0x425121a6615242a621a661949154)) = box36647_9_gram618_run0 := by decide +kernel

private theorem box36647_9_gram618_run : box36647_9_gram617_left.bind (run row36647Orientation.signs 7 0x425121a6615242a621a661949154) = box36647_9_gram618_run0 :=
  box36647_9_gram618_run0_eq

private def box36647_9_gram618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram618_run0 0 0 4 6 (-123071375937893) false).map Grid.toRows)
private def box36647_9_gram618_left : Option (Grid 11) := box36647_9_gram618_leftRows.map Grid.ofRows
private theorem box36647_9_gram618_left_eq : splitChild? row36647Orientation.signs box36647_9_gram618_run0 0 0 4 6 (-123071375937893) false = box36647_9_gram618_left := by decide +kernel

private def box36647_9_gram618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram618_run0 0 0 4 6 (-123071375937893) true).map Grid.toRows)
private def box36647_9_gram618_right : Option (Grid 11) := box36647_9_gram618_rightRows.map Grid.ofRows
private theorem box36647_9_gram618_right_eq : splitChild? row36647Orientation.signs box36647_9_gram618_run0 0 0 4 6 (-123071375937893) true = box36647_9_gram618_right := by decide +kernel

private def box36647_9_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram618_left.bind (run row36647Orientation.signs 6 0x6542425121a6619491549564))).map Grid.toRows)
private def box36647_9_gram619_run0 : Option (Grid 11) := box36647_9_gram619_run0Rows.map Grid.ofRows
private theorem box36647_9_gram619_run0_eq : (box36647_9_gram618_left.bind (run row36647Orientation.signs 6 0x6542425121a6619491549564)) = box36647_9_gram619_run0 := by decide +kernel

private theorem box36647_9_gram619_run : box36647_9_gram618_left.bind (run row36647Orientation.signs 6 0x6542425121a6619491549564) = box36647_9_gram619_run0 :=
  box36647_9_gram619_run0_eq

def box36647_9_gram619 : Tree 11 := .close 6 0x6542425121a6619491549564
private theorem box36647_9_gram619_checked : box36647_9_gram619.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram618_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram619_run (by decide +kernel)

private def box36647_9_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram618_right.bind (run row36647Orientation.signs 5 0x425121a6426561946542))).map Grid.toRows)
private def box36647_9_gram620_run0 : Option (Grid 11) := box36647_9_gram620_run0Rows.map Grid.ofRows
private theorem box36647_9_gram620_run0_eq : (box36647_9_gram618_right.bind (run row36647Orientation.signs 5 0x425121a6426561946542)) = box36647_9_gram620_run0 := by decide +kernel

private theorem box36647_9_gram620_run : box36647_9_gram618_right.bind (run row36647Orientation.signs 5 0x425121a6426561946542) = box36647_9_gram620_run0 :=
  box36647_9_gram620_run0_eq

def box36647_9_gram620 : Tree 11 := .close 5 0x425121a6426561946542
private theorem box36647_9_gram620_checked : box36647_9_gram620.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram618_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram620_run (by decide +kernel)

def box36647_9_gram618 : Tree 11 := .split 7 0x425121a6615242a621a661949154 4 6 (-123071375937893) box36647_9_gram619 box36647_9_gram620
private theorem box36647_9_gram618_checked : box36647_9_gram618.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram617_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram618_run box36647_9_gram618_left_eq box36647_9_gram618_right_eq box36647_9_gram619_checked box36647_9_gram620_checked

private def box36647_9_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram617_right.bind (run row36647Orientation.signs 8 0x425121a6615242a621a661949154a451))).map Grid.toRows)
private def box36647_9_gram621_run0 : Option (Grid 11) := box36647_9_gram621_run0Rows.map Grid.ofRows
private theorem box36647_9_gram621_run0_eq : (box36647_9_gram617_right.bind (run row36647Orientation.signs 8 0x425121a6615242a621a661949154a451)) = box36647_9_gram621_run0 := by decide +kernel

private theorem box36647_9_gram621_run : box36647_9_gram617_right.bind (run row36647Orientation.signs 8 0x425121a6615242a621a661949154a451) = box36647_9_gram621_run0 :=
  box36647_9_gram621_run0_eq

private def box36647_9_gram621_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram621_run0 0 0 4 6 (-123071375937893) false).map Grid.toRows)
private def box36647_9_gram621_left : Option (Grid 11) := box36647_9_gram621_leftRows.map Grid.ofRows
private theorem box36647_9_gram621_left_eq : splitChild? row36647Orientation.signs box36647_9_gram621_run0 0 0 4 6 (-123071375937893) false = box36647_9_gram621_left := by decide +kernel

private def box36647_9_gram621_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram621_run0 0 0 4 6 (-123071375937893) true).map Grid.toRows)
private def box36647_9_gram621_right : Option (Grid 11) := box36647_9_gram621_rightRows.map Grid.ofRows
private theorem box36647_9_gram621_right_eq : splitChild? row36647Orientation.signs box36647_9_gram621_run0 0 0 4 6 (-123071375937893) true = box36647_9_gram621_right := by decide +kernel

private theorem box36647_9_gram622_run : box36647_9_gram621_left.bind (run row36647Orientation.signs 0 0x0) = box36647_9_gram621_left :=
  run_from_zero row36647Orientation.signs 0 box36647_9_gram621_left

private def box36647_9_gram622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram621_left 0 0 5 6 (72774703502950) false).map Grid.toRows)
private def box36647_9_gram622_left : Option (Grid 11) := box36647_9_gram622_leftRows.map Grid.ofRows
private theorem box36647_9_gram622_left_eq : splitChild? row36647Orientation.signs box36647_9_gram621_left 0 0 5 6 (72774703502950) false = box36647_9_gram622_left := by decide +kernel

private def box36647_9_gram622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram621_left 0 0 5 6 (72774703502950) true).map Grid.toRows)
private def box36647_9_gram622_right : Option (Grid 11) := box36647_9_gram622_rightRows.map Grid.ofRows
private theorem box36647_9_gram622_right_eq : splitChild? row36647Orientation.signs box36647_9_gram621_left 0 0 5 6 (72774703502950) true = box36647_9_gram622_right := by decide +kernel

private def box36647_9_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram622_left.bind (run row36647Orientation.signs 4 0x5164615461526542))).map Grid.toRows)
private def box36647_9_gram623_run0 : Option (Grid 11) := box36647_9_gram623_run0Rows.map Grid.ofRows
private theorem box36647_9_gram623_run0_eq : (box36647_9_gram622_left.bind (run row36647Orientation.signs 4 0x5164615461526542)) = box36647_9_gram623_run0 := by decide +kernel

private theorem box36647_9_gram623_run : box36647_9_gram622_left.bind (run row36647Orientation.signs 4 0x5164615461526542) = box36647_9_gram623_run0 :=
  box36647_9_gram623_run0_eq

def box36647_9_gram623 : Tree 11 := .close 4 0x5164615461526542
private theorem box36647_9_gram623_checked : box36647_9_gram623.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram622_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram623_run (by decide +kernel)

private def box36647_9_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram622_right.bind (run row36647Orientation.signs 8 0x425142a621a6a465a265619491646152))).map Grid.toRows)
private def box36647_9_gram624_run0 : Option (Grid 11) := box36647_9_gram624_run0Rows.map Grid.ofRows
private theorem box36647_9_gram624_run0_eq : (box36647_9_gram622_right.bind (run row36647Orientation.signs 8 0x425142a621a6a465a265619491646152)) = box36647_9_gram624_run0 := by decide +kernel

private theorem box36647_9_gram624_run : box36647_9_gram622_right.bind (run row36647Orientation.signs 8 0x425142a621a6a465a265619491646152) = box36647_9_gram624_run0 :=
  box36647_9_gram624_run0_eq

def box36647_9_gram624 : Tree 11 := .close 8 0x425142a621a6a465a265619491646152
private theorem box36647_9_gram624_checked : box36647_9_gram624.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram622_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram624_run (by decide +kernel)

def box36647_9_gram622 : Tree 11 := .split 0 0x0 5 6 (72774703502950) box36647_9_gram623 box36647_9_gram624
private theorem box36647_9_gram622_checked : box36647_9_gram622.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram621_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram622_run box36647_9_gram622_left_eq box36647_9_gram622_right_eq box36647_9_gram623_checked box36647_9_gram624_checked

private def box36647_9_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram621_right.bind (run row36647Orientation.signs 3 0x546264526542))).map Grid.toRows)
private def box36647_9_gram625_run0 : Option (Grid 11) := box36647_9_gram625_run0Rows.map Grid.ofRows
private theorem box36647_9_gram625_run0_eq : (box36647_9_gram621_right.bind (run row36647Orientation.signs 3 0x546264526542)) = box36647_9_gram625_run0 := by decide +kernel

private theorem box36647_9_gram625_run : box36647_9_gram621_right.bind (run row36647Orientation.signs 3 0x546264526542) = box36647_9_gram625_run0 :=
  box36647_9_gram625_run0_eq

def box36647_9_gram625 : Tree 11 := .close 3 0x546264526542
private theorem box36647_9_gram625_checked : box36647_9_gram625.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram621_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram625_run (by decide +kernel)

def box36647_9_gram621 : Tree 11 := .split 8 0x425121a6615242a621a661949154a451 4 6 (-123071375937893) box36647_9_gram622 box36647_9_gram625
private theorem box36647_9_gram621_checked : box36647_9_gram621.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram617_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram621_run box36647_9_gram621_left_eq box36647_9_gram621_right_eq box36647_9_gram622_checked box36647_9_gram625_checked

def box36647_9_gram617 : Tree 11 := .split 1 0xa265 4 5 (123071375937892) box36647_9_gram618 box36647_9_gram621
private theorem box36647_9_gram617_checked : box36647_9_gram617.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram613_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram617_run box36647_9_gram617_left_eq box36647_9_gram617_right_eq box36647_9_gram618_checked box36647_9_gram621_checked

def box36647_9_gram613 : Tree 11 := .split 1 0x6194 5 6 (47626367285479) box36647_9_gram614 box36647_9_gram617
theorem box36647_9_gram613_checked : box36647_9_gram613.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram549_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram613_run box36647_9_gram613_left_eq box36647_9_gram613_right_eq box36647_9_gram614_checked box36647_9_gram617_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
