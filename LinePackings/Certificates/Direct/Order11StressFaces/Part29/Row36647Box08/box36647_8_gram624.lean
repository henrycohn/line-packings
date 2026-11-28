module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

/-! # Gram checks for row 36647 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_8_gram624_run : box36647_8_gram450_right.bind (run row36647Orientation.signs 0 0x0) = box36647_8_gram450_right :=
  run_from_zero row36647Orientation.signs 0 box36647_8_gram450_right

private def box36647_8_gram624_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram450_right 0 0 5 6 (97103733158908) false).map Grid.toRows)
private def box36647_8_gram624_left : Option (Grid 11) := box36647_8_gram624_leftRows.map Grid.ofRows
private theorem box36647_8_gram624_left_eq : splitChild? row36647Orientation.signs box36647_8_gram450_right 0 0 5 6 (97103733158908) false = box36647_8_gram624_left := by decide +kernel

private def box36647_8_gram624_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram450_right 0 0 5 6 (97103733158908) true).map Grid.toRows)
private def box36647_8_gram624_right : Option (Grid 11) := box36647_8_gram624_rightRows.map Grid.ofRows
private theorem box36647_8_gram624_right_eq : splitChild? row36647Orientation.signs box36647_8_gram450_right 0 0 5 6 (97103733158908) true = box36647_8_gram624_right := by decide +kernel

private def box36647_8_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram624_left.bind (run row36647Orientation.signs 2 0x61a5a265))).map Grid.toRows)
private def box36647_8_gram625_run0 : Option (Grid 11) := box36647_8_gram625_run0Rows.map Grid.ofRows
private theorem box36647_8_gram625_run0_eq : (box36647_8_gram624_left.bind (run row36647Orientation.signs 2 0x61a5a265)) = box36647_8_gram625_run0 := by decide +kernel

private theorem box36647_8_gram625_run : box36647_8_gram624_left.bind (run row36647Orientation.signs 2 0x61a5a265) = box36647_8_gram625_run0 :=
  box36647_8_gram625_run0_eq

private def box36647_8_gram625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram625_run0 0 0 4 5 (147595126341609) false).map Grid.toRows)
private def box36647_8_gram625_left : Option (Grid 11) := box36647_8_gram625_leftRows.map Grid.ofRows
private theorem box36647_8_gram625_left_eq : splitChild? row36647Orientation.signs box36647_8_gram625_run0 0 0 4 5 (147595126341609) false = box36647_8_gram625_left := by decide +kernel

private def box36647_8_gram625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram625_run0 0 0 4 5 (147595126341609) true).map Grid.toRows)
private def box36647_8_gram625_right : Option (Grid 11) := box36647_8_gram625_rightRows.map Grid.ofRows
private theorem box36647_8_gram625_right_eq : splitChild? row36647Orientation.signs box36647_8_gram625_run0 0 0 4 5 (147595126341609) true = box36647_8_gram625_right := by decide +kernel

private def box36647_8_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram625_left.bind (run row36647Orientation.signs 3 0x21a661949154))).map Grid.toRows)
private def box36647_8_gram626_run0 : Option (Grid 11) := box36647_8_gram626_run0Rows.map Grid.ofRows
private theorem box36647_8_gram626_run0_eq : (box36647_8_gram625_left.bind (run row36647Orientation.signs 3 0x21a661949154)) = box36647_8_gram626_run0 := by decide +kernel

private theorem box36647_8_gram626_run : box36647_8_gram625_left.bind (run row36647Orientation.signs 3 0x21a661949154) = box36647_8_gram626_run0 :=
  box36647_8_gram626_run0_eq

private def box36647_8_gram626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram626_run0 0 0 4 6 (-46612339976207) false).map Grid.toRows)
private def box36647_8_gram626_left : Option (Grid 11) := box36647_8_gram626_leftRows.map Grid.ofRows
private theorem box36647_8_gram626_left_eq : splitChild? row36647Orientation.signs box36647_8_gram626_run0 0 0 4 6 (-46612339976207) false = box36647_8_gram626_left := by decide +kernel

private def box36647_8_gram626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram626_run0 0 0 4 6 (-46612339976207) true).map Grid.toRows)
private def box36647_8_gram626_right : Option (Grid 11) := box36647_8_gram626_rightRows.map Grid.ofRows
private theorem box36647_8_gram626_right_eq : splitChild? row36647Orientation.signs box36647_8_gram626_run0 0 0 4 6 (-46612339976207) true = box36647_8_gram626_right := by decide +kernel

private def box36647_8_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram626_left.bind (run row36647Orientation.signs 8 0x654154a664a561a5a4626542425142a621a66194))).map Grid.toRows)
private def box36647_8_gram627_run0 : Option (Grid 11) := box36647_8_gram627_run0Rows.map Grid.ofRows
private theorem box36647_8_gram627_run0_eq : (box36647_8_gram626_left.bind (run row36647Orientation.signs 8 0x654154a664a561a5a4626542425142a621a66194)) = box36647_8_gram627_run0 := by decide +kernel

private def box36647_8_gram627_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram627_run0.bind (run row36647Orientation.signs 2 0x654154a6))).map Grid.toRows)
private def box36647_8_gram627_run8 : Option (Grid 11) := box36647_8_gram627_run8Rows.map Grid.ofRows
private theorem box36647_8_gram627_run8_eq : (box36647_8_gram627_run0.bind (run row36647Orientation.signs 2 0x654154a6)) = box36647_8_gram627_run8 := by decide +kernel

private theorem box36647_8_gram627_run : box36647_8_gram626_left.bind (run row36647Orientation.signs 10 0x654154a664a561a5a4626542425142a621a66194) = box36647_8_gram627_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x654154a664a561a5a4626542425142a621a66194 box36647_8_gram627_run0_eq (box36647_8_gram627_run8_eq)

def box36647_8_gram627 : Tree 11 := .close 10 0x654154a664a561a5a4626542425142a621a66194
private theorem box36647_8_gram627_checked : box36647_8_gram627.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram626_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram627_run (by decide +kernel)

private def box36647_8_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram626_right.bind (run row36647Orientation.signs 4 0x6541619461526541))).map Grid.toRows)
private def box36647_8_gram628_run0 : Option (Grid 11) := box36647_8_gram628_run0Rows.map Grid.ofRows
private theorem box36647_8_gram628_run0_eq : (box36647_8_gram626_right.bind (run row36647Orientation.signs 4 0x6541619461526541)) = box36647_8_gram628_run0 := by decide +kernel

private theorem box36647_8_gram628_run : box36647_8_gram626_right.bind (run row36647Orientation.signs 4 0x6541619461526541) = box36647_8_gram628_run0 :=
  box36647_8_gram628_run0_eq

def box36647_8_gram628 : Tree 11 := .close 4 0x6541619461526541
private theorem box36647_8_gram628_checked : box36647_8_gram628.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram626_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram628_run (by decide +kernel)

def box36647_8_gram626 : Tree 11 := .split 3 0x21a661949154 4 6 (-46612339976207) box36647_8_gram627 box36647_8_gram628
private theorem box36647_8_gram626_checked : box36647_8_gram626.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram625_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram626_run box36647_8_gram626_left_eq box36647_8_gram626_right_eq box36647_8_gram627_checked box36647_8_gram628_checked

private def box36647_8_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram625_right.bind (run row36647Orientation.signs 8 0x91544251954121505041915440519541504142a6a4514051))).map Grid.toRows)
private def box36647_8_gram629_run0 : Option (Grid 11) := box36647_8_gram629_run0Rows.map Grid.ofRows
private theorem box36647_8_gram629_run0_eq : (box36647_8_gram625_right.bind (run row36647Orientation.signs 8 0x91544251954121505041915440519541504142a6a4514051)) = box36647_8_gram629_run0 := by decide +kernel

private def box36647_8_gram629_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram629_run0.bind (run row36647Orientation.signs 4 0x9154425195412150))).map Grid.toRows)
private def box36647_8_gram629_run8 : Option (Grid 11) := box36647_8_gram629_run8Rows.map Grid.ofRows
private theorem box36647_8_gram629_run8_eq : (box36647_8_gram629_run0.bind (run row36647Orientation.signs 4 0x9154425195412150)) = box36647_8_gram629_run8 := by decide +kernel

private theorem box36647_8_gram629_run : box36647_8_gram625_right.bind (run row36647Orientation.signs 12 0x91544251954121505041915440519541504142a6a4514051) = box36647_8_gram629_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x91544251954121505041915440519541504142a6a4514051 box36647_8_gram629_run0_eq (box36647_8_gram629_run8_eq)

private def box36647_8_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram629_run8 0 0 4 6 (-46612339976207) false).map Grid.toRows)
private def box36647_8_gram629_left : Option (Grid 11) := box36647_8_gram629_leftRows.map Grid.ofRows
private theorem box36647_8_gram629_left_eq : splitChild? row36647Orientation.signs box36647_8_gram629_run8 0 0 4 6 (-46612339976207) false = box36647_8_gram629_left := by decide +kernel

private def box36647_8_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram629_run8 0 0 4 6 (-46612339976207) true).map Grid.toRows)
private def box36647_8_gram629_right : Option (Grid 11) := box36647_8_gram629_rightRows.map Grid.ofRows
private theorem box36647_8_gram629_right_eq : splitChild? row36647Orientation.signs box36647_8_gram629_run8 0 0 4 6 (-46612339976207) true = box36647_8_gram629_right := by decide +kernel

private def box36647_8_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram629_left.bind (run row36647Orientation.signs 2 0x42a66194))).map Grid.toRows)
private def box36647_8_gram630_run0 : Option (Grid 11) := box36647_8_gram630_run0Rows.map Grid.ofRows
private theorem box36647_8_gram630_run0_eq : (box36647_8_gram629_left.bind (run row36647Orientation.signs 2 0x42a66194)) = box36647_8_gram630_run0 := by decide +kernel

private theorem box36647_8_gram630_run : box36647_8_gram629_left.bind (run row36647Orientation.signs 2 0x42a66194) = box36647_8_gram630_run0 :=
  box36647_8_gram630_run0_eq

private def box36647_8_gram630_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram630_run0 0 0 5 6 (46612339976207) false).map Grid.toRows)
private def box36647_8_gram630_left : Option (Grid 11) := box36647_8_gram630_leftRows.map Grid.ofRows
private theorem box36647_8_gram630_left_eq : splitChild? row36647Orientation.signs box36647_8_gram630_run0 0 0 5 6 (46612339976207) false = box36647_8_gram630_left := by decide +kernel

private def box36647_8_gram630_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram630_run0 0 0 5 6 (46612339976207) true).map Grid.toRows)
private def box36647_8_gram630_right : Option (Grid 11) := box36647_8_gram630_rightRows.map Grid.ofRows
private theorem box36647_8_gram630_right_eq : splitChild? row36647Orientation.signs box36647_8_gram630_run0 0 0 5 6 (46612339976207) true = box36647_8_gram630_right := by decide +kernel

private def box36647_8_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram630_left.bind (run row36647Orientation.signs 4 0x61949164615461a5))).map Grid.toRows)
private def box36647_8_gram631_run0 : Option (Grid 11) := box36647_8_gram631_run0Rows.map Grid.ofRows
private theorem box36647_8_gram631_run0_eq : (box36647_8_gram630_left.bind (run row36647Orientation.signs 4 0x61949164615461a5)) = box36647_8_gram631_run0 := by decide +kernel

private theorem box36647_8_gram631_run : box36647_8_gram630_left.bind (run row36647Orientation.signs 4 0x61949164615461a5) = box36647_8_gram631_run0 :=
  box36647_8_gram631_run0_eq

def box36647_8_gram631 : Tree 11 := .close 4 0x61949164615461a5
private theorem box36647_8_gram631_checked : box36647_8_gram631.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram630_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram631_run (by decide +kernel)

private def box36647_8_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram630_right.bind (run row36647Orientation.signs 1 0x6152))).map Grid.toRows)
private def box36647_8_gram632_run0 : Option (Grid 11) := box36647_8_gram632_run0Rows.map Grid.ofRows
private theorem box36647_8_gram632_run0_eq : (box36647_8_gram630_right.bind (run row36647Orientation.signs 1 0x6152)) = box36647_8_gram632_run0 := by decide +kernel

private theorem box36647_8_gram632_run : box36647_8_gram630_right.bind (run row36647Orientation.signs 1 0x6152) = box36647_8_gram632_run0 :=
  box36647_8_gram632_run0_eq

private def box36647_8_gram632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram632_run0 0 0 4 5 (172840822932959) false).map Grid.toRows)
private def box36647_8_gram632_left : Option (Grid 11) := box36647_8_gram632_leftRows.map Grid.ofRows
private theorem box36647_8_gram632_left_eq : splitChild? row36647Orientation.signs box36647_8_gram632_run0 0 0 4 5 (172840822932959) false = box36647_8_gram632_left := by decide +kernel

private def box36647_8_gram632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram632_run0 0 0 4 5 (172840822932959) true).map Grid.toRows)
private def box36647_8_gram632_right : Option (Grid 11) := box36647_8_gram632_rightRows.map Grid.ofRows
private theorem box36647_8_gram632_right_eq : splitChild? row36647Orientation.signs box36647_8_gram632_run0 0 0 4 5 (172840822932959) true = box36647_8_gram632_right := by decide +kernel

private def box36647_8_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram632_left.bind (run row36647Orientation.signs 3 0x645265424251))).map Grid.toRows)
private def box36647_8_gram633_run0 : Option (Grid 11) := box36647_8_gram633_run0Rows.map Grid.ofRows
private theorem box36647_8_gram633_run0_eq : (box36647_8_gram632_left.bind (run row36647Orientation.signs 3 0x645265424251)) = box36647_8_gram633_run0 := by decide +kernel

private theorem box36647_8_gram633_run : box36647_8_gram632_left.bind (run row36647Orientation.signs 3 0x645265424251) = box36647_8_gram633_run0 :=
  box36647_8_gram633_run0_eq

def box36647_8_gram633 : Tree 11 := .close 3 0x645265424251
private theorem box36647_8_gram633_checked : box36647_8_gram633.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram632_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram633_run (by decide +kernel)

private def box36647_8_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram632_right.bind (run row36647Orientation.signs 6 0x41a661a461949154a4519541))).map Grid.toRows)
private def box36647_8_gram634_run0 : Option (Grid 11) := box36647_8_gram634_run0Rows.map Grid.ofRows
private theorem box36647_8_gram634_run0_eq : (box36647_8_gram632_right.bind (run row36647Orientation.signs 6 0x41a661a461949154a4519541)) = box36647_8_gram634_run0 := by decide +kernel

private theorem box36647_8_gram634_run : box36647_8_gram632_right.bind (run row36647Orientation.signs 6 0x41a661a461949154a4519541) = box36647_8_gram634_run0 :=
  box36647_8_gram634_run0_eq

def box36647_8_gram634 : Tree 11 := .close 6 0x41a661a461949154a4519541
private theorem box36647_8_gram634_checked : box36647_8_gram634.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram632_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram634_run (by decide +kernel)

def box36647_8_gram632 : Tree 11 := .split 1 0x6152 4 5 (172840822932959) box36647_8_gram633 box36647_8_gram634
private theorem box36647_8_gram632_checked : box36647_8_gram632.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram630_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram632_run box36647_8_gram632_left_eq box36647_8_gram632_right_eq box36647_8_gram633_checked box36647_8_gram634_checked

def box36647_8_gram630 : Tree 11 := .split 2 0x42a66194 5 6 (46612339976207) box36647_8_gram631 box36647_8_gram632
private theorem box36647_8_gram630_checked : box36647_8_gram630.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram629_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram630_run box36647_8_gram630_left_eq box36647_8_gram630_right_eq box36647_8_gram631_checked box36647_8_gram632_checked

private def box36647_8_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram629_right.bind (run row36647Orientation.signs 8 0x65424251654154a642a621a66194a462))).map Grid.toRows)
private def box36647_8_gram635_run0 : Option (Grid 11) := box36647_8_gram635_run0Rows.map Grid.ofRows
private theorem box36647_8_gram635_run0_eq : (box36647_8_gram629_right.bind (run row36647Orientation.signs 8 0x65424251654154a642a621a66194a462)) = box36647_8_gram635_run0 := by decide +kernel

private theorem box36647_8_gram635_run : box36647_8_gram629_right.bind (run row36647Orientation.signs 8 0x65424251654154a642a621a66194a462) = box36647_8_gram635_run0 :=
  box36647_8_gram635_run0_eq

def box36647_8_gram635 : Tree 11 := .close 8 0x65424251654154a642a621a66194a462
private theorem box36647_8_gram635_checked : box36647_8_gram635.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram629_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram635_run (by decide +kernel)

def box36647_8_gram629 : Tree 11 := .split 12 0x91544251954121505041915440519541504142a6a4514051 4 6 (-46612339976207) box36647_8_gram630 box36647_8_gram635
private theorem box36647_8_gram629_checked : box36647_8_gram629.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram625_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram629_run box36647_8_gram629_left_eq box36647_8_gram629_right_eq box36647_8_gram630_checked box36647_8_gram635_checked

def box36647_8_gram625 : Tree 11 := .split 2 0x61a5a265 4 5 (147595126341609) box36647_8_gram626 box36647_8_gram629
private theorem box36647_8_gram625_checked : box36647_8_gram625.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram624_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram625_run box36647_8_gram625_left_eq box36647_8_gram625_right_eq box36647_8_gram626_checked box36647_8_gram629_checked

private theorem box36647_8_gram636_run : box36647_8_gram624_right.bind (run row36647Orientation.signs 0 0x0) = box36647_8_gram624_right :=
  run_from_zero row36647Orientation.signs 0 box36647_8_gram624_right

private def box36647_8_gram636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram624_right 0 0 4 5 (147595126341609) false).map Grid.toRows)
private def box36647_8_gram636_left : Option (Grid 11) := box36647_8_gram636_leftRows.map Grid.ofRows
private theorem box36647_8_gram636_left_eq : splitChild? row36647Orientation.signs box36647_8_gram624_right 0 0 4 5 (147595126341609) false = box36647_8_gram636_left := by decide +kernel

private def box36647_8_gram636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram624_right 0 0 4 5 (147595126341609) true).map Grid.toRows)
private def box36647_8_gram636_right : Option (Grid 11) := box36647_8_gram636_rightRows.map Grid.ofRows
private theorem box36647_8_gram636_right_eq : splitChild? row36647Orientation.signs box36647_8_gram624_right 0 0 4 5 (147595126341609) true = box36647_8_gram636_right := by decide +kernel

private theorem box36647_8_gram637_run : box36647_8_gram636_left.bind (run row36647Orientation.signs 0 0x0) = box36647_8_gram636_left :=
  run_from_zero row36647Orientation.signs 0 box36647_8_gram636_left

private def box36647_8_gram637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram636_left 0 0 4 6 (-46612339976207) false).map Grid.toRows)
private def box36647_8_gram637_left : Option (Grid 11) := box36647_8_gram637_leftRows.map Grid.ofRows
private theorem box36647_8_gram637_left_eq : splitChild? row36647Orientation.signs box36647_8_gram636_left 0 0 4 6 (-46612339976207) false = box36647_8_gram637_left := by decide +kernel

private def box36647_8_gram637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram636_left 0 0 4 6 (-46612339976207) true).map Grid.toRows)
private def box36647_8_gram637_right : Option (Grid 11) := box36647_8_gram637_rightRows.map Grid.ofRows
private theorem box36647_8_gram637_right_eq : splitChild? row36647Orientation.signs box36647_8_gram636_left 0 0 4 6 (-46612339976207) true = box36647_8_gram637_right := by decide +kernel

private def box36647_8_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram637_left.bind (run row36647Orientation.signs 1 0x9564))).map Grid.toRows)
private def box36647_8_gram638_run0 : Option (Grid 11) := box36647_8_gram638_run0Rows.map Grid.ofRows
private theorem box36647_8_gram638_run0_eq : (box36647_8_gram637_left.bind (run row36647Orientation.signs 1 0x9564)) = box36647_8_gram638_run0 := by decide +kernel

private theorem box36647_8_gram638_run : box36647_8_gram637_left.bind (run row36647Orientation.signs 1 0x9564) = box36647_8_gram638_run0 :=
  box36647_8_gram638_run0_eq

private def box36647_8_gram638_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram638_run0 0 0 5 6 (147595126341609) false).map Grid.toRows)
private def box36647_8_gram638_left : Option (Grid 11) := box36647_8_gram638_leftRows.map Grid.ofRows
private theorem box36647_8_gram638_left_eq : splitChild? row36647Orientation.signs box36647_8_gram638_run0 0 0 5 6 (147595126341609) false = box36647_8_gram638_left := by decide +kernel

private def box36647_8_gram638_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram638_run0 0 0 5 6 (147595126341609) true).map Grid.toRows)
private def box36647_8_gram638_right : Option (Grid 11) := box36647_8_gram638_rightRows.map Grid.ofRows
private theorem box36647_8_gram638_right_eq : splitChild? row36647Orientation.signs box36647_8_gram638_run0 0 0 5 6 (147595126341609) true = box36647_8_gram638_right := by decide +kernel

private def box36647_8_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram638_left.bind (run row36647Orientation.signs 4 0x615242a621a5a265))).map Grid.toRows)
private def box36647_8_gram639_run0 : Option (Grid 11) := box36647_8_gram639_run0Rows.map Grid.ofRows
private theorem box36647_8_gram639_run0_eq : (box36647_8_gram638_left.bind (run row36647Orientation.signs 4 0x615242a621a5a265)) = box36647_8_gram639_run0 := by decide +kernel

private theorem box36647_8_gram639_run : box36647_8_gram638_left.bind (run row36647Orientation.signs 4 0x615242a621a5a265) = box36647_8_gram639_run0 :=
  box36647_8_gram639_run0_eq

private def box36647_8_gram639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram639_run0 0 0 4 5 (122349429750258) false).map Grid.toRows)
private def box36647_8_gram639_left : Option (Grid 11) := box36647_8_gram639_leftRows.map Grid.ofRows
private theorem box36647_8_gram639_left_eq : splitChild? row36647Orientation.signs box36647_8_gram639_run0 0 0 4 5 (122349429750258) false = box36647_8_gram639_left := by decide +kernel

private def box36647_8_gram639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram639_run0 0 0 4 5 (122349429750258) true).map Grid.toRows)
private def box36647_8_gram639_right : Option (Grid 11) := box36647_8_gram639_rightRows.map Grid.ofRows
private theorem box36647_8_gram639_right_eq : splitChild? row36647Orientation.signs box36647_8_gram639_run0 0 0 4 5 (122349429750258) true = box36647_8_gram639_right := by decide +kernel

private def box36647_8_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram639_left.bind (run row36647Orientation.signs 6 0x425121a5a265426565424251))).map Grid.toRows)
private def box36647_8_gram640_run0 : Option (Grid 11) := box36647_8_gram640_run0Rows.map Grid.ofRows
private theorem box36647_8_gram640_run0_eq : (box36647_8_gram639_left.bind (run row36647Orientation.signs 6 0x425121a5a265426565424251)) = box36647_8_gram640_run0 := by decide +kernel

private theorem box36647_8_gram640_run : box36647_8_gram639_left.bind (run row36647Orientation.signs 6 0x425121a5a265426565424251) = box36647_8_gram640_run0 :=
  box36647_8_gram640_run0_eq

def box36647_8_gram640 : Tree 11 := .close 6 0x425121a5a265426565424251
private theorem box36647_8_gram640_checked : box36647_8_gram640.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram639_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram640_run (by decide +kernel)

private def box36647_8_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram639_right.bind (run row36647Orientation.signs 7 0x6542425142a621a661949154a451))).map Grid.toRows)
private def box36647_8_gram641_run0 : Option (Grid 11) := box36647_8_gram641_run0Rows.map Grid.ofRows
private theorem box36647_8_gram641_run0_eq : (box36647_8_gram639_right.bind (run row36647Orientation.signs 7 0x6542425142a621a661949154a451)) = box36647_8_gram641_run0 := by decide +kernel

private theorem box36647_8_gram641_run : box36647_8_gram639_right.bind (run row36647Orientation.signs 7 0x6542425142a621a661949154a451) = box36647_8_gram641_run0 :=
  box36647_8_gram641_run0_eq

def box36647_8_gram641 : Tree 11 := .close 7 0x6542425142a621a661949154a451
private theorem box36647_8_gram641_checked : box36647_8_gram641.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram639_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram641_run (by decide +kernel)

def box36647_8_gram639 : Tree 11 := .split 4 0x615242a621a5a265 4 5 (122349429750258) box36647_8_gram640 box36647_8_gram641
private theorem box36647_8_gram639_checked : box36647_8_gram639.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram638_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram639_run box36647_8_gram639_left_eq box36647_8_gram639_right_eq box36647_8_gram640_checked box36647_8_gram641_checked

private def box36647_8_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram638_right.bind (run row36647Orientation.signs 8 0x7294726464727462764242767694647274624251215042977694746250626052425121504297769474625062605242514296927621a5a265506276526052))).map Grid.toRows)
private def box36647_8_gram642_run0 : Option (Grid 11) := box36647_8_gram642_run0Rows.map Grid.ofRows
private theorem box36647_8_gram642_run0_eq : (box36647_8_gram638_right.bind (run row36647Orientation.signs 8 0x7294726464727462764242767694647274624251215042977694746250626052425121504297769474625062605242514296927621a5a265506276526052)) = box36647_8_gram642_run0 := by decide +kernel

private def box36647_8_gram642_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram642_run0.bind (run row36647Orientation.signs 8 0x72947264647274627642427676946472746242512150429776947462506260524251215042977694746250626052))).map Grid.toRows)
private def box36647_8_gram642_run8 : Option (Grid 11) := box36647_8_gram642_run8Rows.map Grid.ofRows
private theorem box36647_8_gram642_run8_eq : (box36647_8_gram642_run0.bind (run row36647Orientation.signs 8 0x72947264647274627642427676946472746242512150429776947462506260524251215042977694746250626052)) = box36647_8_gram642_run8 := by decide +kernel

private def box36647_8_gram642_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram642_run8.bind (run row36647Orientation.signs 8 0x729472646472746276424276769464727462425121504297769474625062))).map Grid.toRows)
private def box36647_8_gram642_run16 : Option (Grid 11) := box36647_8_gram642_run16Rows.map Grid.ofRows
private theorem box36647_8_gram642_run16_eq : (box36647_8_gram642_run8.bind (run row36647Orientation.signs 8 0x729472646472746276424276769464727462425121504297769474625062)) = box36647_8_gram642_run16 := by decide +kernel

private def box36647_8_gram642_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram642_run16.bind (run row36647Orientation.signs 7 0x7294726464727462764242767694))).map Grid.toRows)
private def box36647_8_gram642_run24 : Option (Grid 11) := box36647_8_gram642_run24Rows.map Grid.ofRows
private theorem box36647_8_gram642_run24_eq : (box36647_8_gram642_run16.bind (run row36647Orientation.signs 7 0x7294726464727462764242767694)) = box36647_8_gram642_run24 := by decide +kernel

private theorem box36647_8_gram642_run : box36647_8_gram638_right.bind (run row36647Orientation.signs 31 0x7294726464727462764242767694647274624251215042977694746250626052425121504297769474625062605242514296927621a5a265506276526052) = box36647_8_gram642_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x7294726464727462764242767694647274624251215042977694746250626052425121504297769474625062605242514296927621a5a265506276526052 box36647_8_gram642_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x72947264647274627642427676946472746242512150429776947462506260524251215042977694746250626052 box36647_8_gram642_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x729472646472746276424276769464727462425121504297769474625062 box36647_8_gram642_run16_eq (box36647_8_gram642_run24_eq)))

def box36647_8_gram642 : Tree 11 := .close 31 0x7294726464727462764242767694647274624251215042977694746250626052425121504297769474625062605242514296927621a5a265506276526052
private theorem box36647_8_gram642_checked : box36647_8_gram642.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram638_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram642_run (by decide +kernel)

def box36647_8_gram638 : Tree 11 := .split 1 0x9564 5 6 (147595126341609) box36647_8_gram639 box36647_8_gram642
private theorem box36647_8_gram638_checked : box36647_8_gram638.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram637_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram638_run box36647_8_gram638_left_eq box36647_8_gram638_right_eq box36647_8_gram639_checked box36647_8_gram642_checked

private theorem box36647_8_gram643_run : box36647_8_gram637_right.bind (run row36647Orientation.signs 0 0x0) = box36647_8_gram637_right :=
  run_from_zero row36647Orientation.signs 0 box36647_8_gram637_right

private def box36647_8_gram643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram637_right 0 0 5 6 (147595126341609) false).map Grid.toRows)
private def box36647_8_gram643_left : Option (Grid 11) := box36647_8_gram643_leftRows.map Grid.ofRows
private theorem box36647_8_gram643_left_eq : splitChild? row36647Orientation.signs box36647_8_gram637_right 0 0 5 6 (147595126341609) false = box36647_8_gram643_left := by decide +kernel

private def box36647_8_gram643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram637_right 0 0 5 6 (147595126341609) true).map Grid.toRows)
private def box36647_8_gram643_right : Option (Grid 11) := box36647_8_gram643_rightRows.map Grid.ofRows
private theorem box36647_8_gram643_right_eq : splitChild? row36647Orientation.signs box36647_8_gram637_right 0 0 5 6 (147595126341609) true = box36647_8_gram643_right := by decide +kernel

private def box36647_8_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram643_left.bind (run row36647Orientation.signs 4 0x6452425142a6a265))).map Grid.toRows)
private def box36647_8_gram644_run0 : Option (Grid 11) := box36647_8_gram644_run0Rows.map Grid.ofRows
private theorem box36647_8_gram644_run0_eq : (box36647_8_gram643_left.bind (run row36647Orientation.signs 4 0x6452425142a6a265)) = box36647_8_gram644_run0 := by decide +kernel

private theorem box36647_8_gram644_run : box36647_8_gram643_left.bind (run row36647Orientation.signs 4 0x6452425142a6a265) = box36647_8_gram644_run0 :=
  box36647_8_gram644_run0_eq

def box36647_8_gram644 : Tree 11 := .close 4 0x6452425142a6a265
private theorem box36647_8_gram644_checked : box36647_8_gram644.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram643_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram644_run (by decide +kernel)

private def box36647_8_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram643_right.bind (run row36647Orientation.signs 8 0x429692764276746276424251429621a5a2657652))).map Grid.toRows)
private def box36647_8_gram645_run0 : Option (Grid 11) := box36647_8_gram645_run0Rows.map Grid.ofRows
private theorem box36647_8_gram645_run0_eq : (box36647_8_gram643_right.bind (run row36647Orientation.signs 8 0x429692764276746276424251429621a5a2657652)) = box36647_8_gram645_run0 := by decide +kernel

private def box36647_8_gram645_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram645_run0.bind (run row36647Orientation.signs 2 0x42969276))).map Grid.toRows)
private def box36647_8_gram645_run8 : Option (Grid 11) := box36647_8_gram645_run8Rows.map Grid.ofRows
private theorem box36647_8_gram645_run8_eq : (box36647_8_gram645_run0.bind (run row36647Orientation.signs 2 0x42969276)) = box36647_8_gram645_run8 := by decide +kernel

private theorem box36647_8_gram645_run : box36647_8_gram643_right.bind (run row36647Orientation.signs 10 0x429692764276746276424251429621a5a2657652) = box36647_8_gram645_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x429692764276746276424251429621a5a2657652 box36647_8_gram645_run0_eq (box36647_8_gram645_run8_eq)

def box36647_8_gram645 : Tree 11 := .close 10 0x429692764276746276424251429621a5a2657652
private theorem box36647_8_gram645_checked : box36647_8_gram645.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram643_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram645_run (by decide +kernel)

def box36647_8_gram643 : Tree 11 := .split 0 0x0 5 6 (147595126341609) box36647_8_gram644 box36647_8_gram645
private theorem box36647_8_gram643_checked : box36647_8_gram643.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram637_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram643_run box36647_8_gram643_left_eq box36647_8_gram643_right_eq box36647_8_gram644_checked box36647_8_gram645_checked

def box36647_8_gram637 : Tree 11 := .split 0 0x0 4 6 (-46612339976207) box36647_8_gram638 box36647_8_gram643
private theorem box36647_8_gram637_checked : box36647_8_gram637.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram636_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram637_run box36647_8_gram637_left_eq box36647_8_gram637_right_eq box36647_8_gram638_checked box36647_8_gram643_checked

private def box36647_8_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram636_right.bind (run row36647Orientation.signs 8 0x42512150504140515041405150414051504140515041a45174514051))).map Grid.toRows)
private def box36647_8_gram646_run0 : Option (Grid 11) := box36647_8_gram646_run0Rows.map Grid.ofRows
private theorem box36647_8_gram646_run0_eq : (box36647_8_gram636_right.bind (run row36647Orientation.signs 8 0x42512150504140515041405150414051504140515041a45174514051)) = box36647_8_gram646_run0 := by decide +kernel

private def box36647_8_gram646_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram646_run0.bind (run row36647Orientation.signs 6 0x425121505041405150414051))).map Grid.toRows)
private def box36647_8_gram646_run8 : Option (Grid 11) := box36647_8_gram646_run8Rows.map Grid.ofRows
private theorem box36647_8_gram646_run8_eq : (box36647_8_gram646_run0.bind (run row36647Orientation.signs 6 0x425121505041405150414051)) = box36647_8_gram646_run8 := by decide +kernel

private theorem box36647_8_gram646_run : box36647_8_gram636_right.bind (run row36647Orientation.signs 14 0x42512150504140515041405150414051504140515041a45174514051) = box36647_8_gram646_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x42512150504140515041405150414051504140515041a45174514051 box36647_8_gram646_run0_eq (box36647_8_gram646_run8_eq)

private def box36647_8_gram646_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram646_run8 0 0 4 6 (-46612339976207) false).map Grid.toRows)
private def box36647_8_gram646_left : Option (Grid 11) := box36647_8_gram646_leftRows.map Grid.ofRows
private theorem box36647_8_gram646_left_eq : splitChild? row36647Orientation.signs box36647_8_gram646_run8 0 0 4 6 (-46612339976207) false = box36647_8_gram646_left := by decide +kernel

private def box36647_8_gram646_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram646_run8 0 0 4 6 (-46612339976207) true).map Grid.toRows)
private def box36647_8_gram646_right : Option (Grid 11) := box36647_8_gram646_rightRows.map Grid.ofRows
private theorem box36647_8_gram646_right_eq : splitChild? row36647Orientation.signs box36647_8_gram646_run8 0 0 4 6 (-46612339976207) true = box36647_8_gram646_right := by decide +kernel

private theorem box36647_8_gram647_run : box36647_8_gram646_left.bind (run row36647Orientation.signs 0 0x0) = box36647_8_gram646_left :=
  run_from_zero row36647Orientation.signs 0 box36647_8_gram646_left

private def box36647_8_gram647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram646_left 0 0 5 6 (147595126341609) false).map Grid.toRows)
private def box36647_8_gram647_left : Option (Grid 11) := box36647_8_gram647_leftRows.map Grid.ofRows
private theorem box36647_8_gram647_left_eq : splitChild? row36647Orientation.signs box36647_8_gram646_left 0 0 5 6 (147595126341609) false = box36647_8_gram647_left := by decide +kernel

private def box36647_8_gram647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram646_left 0 0 5 6 (147595126341609) true).map Grid.toRows)
private def box36647_8_gram647_right : Option (Grid 11) := box36647_8_gram647_rightRows.map Grid.ofRows
private theorem box36647_8_gram647_right_eq : splitChild? row36647Orientation.signs box36647_8_gram646_left 0 0 5 6 (147595126341609) true = box36647_8_gram647_right := by decide +kernel

private def box36647_8_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram647_left.bind (run row36647Orientation.signs 3 0x42a6a2656152))).map Grid.toRows)
private def box36647_8_gram648_run0 : Option (Grid 11) := box36647_8_gram648_run0Rows.map Grid.ofRows
private theorem box36647_8_gram648_run0_eq : (box36647_8_gram647_left.bind (run row36647Orientation.signs 3 0x42a6a2656152)) = box36647_8_gram648_run0 := by decide +kernel

private theorem box36647_8_gram648_run : box36647_8_gram647_left.bind (run row36647Orientation.signs 3 0x42a6a2656152) = box36647_8_gram648_run0 :=
  box36647_8_gram648_run0_eq

private def box36647_8_gram648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram648_run0 0 0 4 5 (172840822932959) false).map Grid.toRows)
private def box36647_8_gram648_left : Option (Grid 11) := box36647_8_gram648_leftRows.map Grid.ofRows
private theorem box36647_8_gram648_left_eq : splitChild? row36647Orientation.signs box36647_8_gram648_run0 0 0 4 5 (172840822932959) false = box36647_8_gram648_left := by decide +kernel

private def box36647_8_gram648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram648_run0 0 0 4 5 (172840822932959) true).map Grid.toRows)
private def box36647_8_gram648_right : Option (Grid 11) := box36647_8_gram648_rightRows.map Grid.ofRows
private theorem box36647_8_gram648_right_eq : splitChild? row36647Orientation.signs box36647_8_gram648_run0 0 0 4 5 (172840822932959) true = box36647_8_gram648_right := by decide +kernel

private def box36647_8_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram648_left.bind (run row36647Orientation.signs 8 0x64a1a461a42121a46194a264915464524251))).map Grid.toRows)
private def box36647_8_gram649_run0 : Option (Grid 11) := box36647_8_gram649_run0Rows.map Grid.ofRows
private theorem box36647_8_gram649_run0_eq : (box36647_8_gram648_left.bind (run row36647Orientation.signs 8 0x64a1a461a42121a46194a264915464524251)) = box36647_8_gram649_run0 := by decide +kernel

private def box36647_8_gram649_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram649_run0.bind (run row36647Orientation.signs 1 0x64a1))).map Grid.toRows)
private def box36647_8_gram649_run8 : Option (Grid 11) := box36647_8_gram649_run8Rows.map Grid.ofRows
private theorem box36647_8_gram649_run8_eq : (box36647_8_gram649_run0.bind (run row36647Orientation.signs 1 0x64a1)) = box36647_8_gram649_run8 := by decide +kernel

private theorem box36647_8_gram649_run : box36647_8_gram648_left.bind (run row36647Orientation.signs 9 0x64a1a461a42121a46194a264915464524251) = box36647_8_gram649_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x64a1a461a42121a46194a264915464524251 box36647_8_gram649_run0_eq (box36647_8_gram649_run8_eq)

def box36647_8_gram649 : Tree 11 := .close 9 0x64a1a461a42121a46194a264915464524251
private theorem box36647_8_gram649_checked : box36647_8_gram649.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram648_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram649_run (by decide +kernel)

private def box36647_8_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram648_right.bind (run row36647Orientation.signs 8 0x614264a142a1a461a26121a661a461949154a4519541))).map Grid.toRows)
private def box36647_8_gram650_run0 : Option (Grid 11) := box36647_8_gram650_run0Rows.map Grid.ofRows
private theorem box36647_8_gram650_run0_eq : (box36647_8_gram648_right.bind (run row36647Orientation.signs 8 0x614264a142a1a461a26121a661a461949154a4519541)) = box36647_8_gram650_run0 := by decide +kernel

private def box36647_8_gram650_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram650_run0.bind (run row36647Orientation.signs 3 0x614264a142a1))).map Grid.toRows)
private def box36647_8_gram650_run8 : Option (Grid 11) := box36647_8_gram650_run8Rows.map Grid.ofRows
private theorem box36647_8_gram650_run8_eq : (box36647_8_gram650_run0.bind (run row36647Orientation.signs 3 0x614264a142a1)) = box36647_8_gram650_run8 := by decide +kernel

private theorem box36647_8_gram650_run : box36647_8_gram648_right.bind (run row36647Orientation.signs 11 0x614264a142a1a461a26121a661a461949154a4519541) = box36647_8_gram650_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x614264a142a1a461a26121a661a461949154a4519541 box36647_8_gram650_run0_eq (box36647_8_gram650_run8_eq)

def box36647_8_gram650 : Tree 11 := .close 11 0x614264a142a1a461a26121a661a461949154a4519541
private theorem box36647_8_gram650_checked : box36647_8_gram650.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram648_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram650_run (by decide +kernel)

def box36647_8_gram648 : Tree 11 := .split 3 0x42a6a2656152 4 5 (172840822932959) box36647_8_gram649 box36647_8_gram650
private theorem box36647_8_gram648_checked : box36647_8_gram648.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram647_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram648_run box36647_8_gram648_left_eq box36647_8_gram648_right_eq box36647_8_gram649_checked box36647_8_gram650_checked

private def box36647_8_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram647_right.bind (run row36647Orientation.signs 5 0x71a2427642a5a2657652))).map Grid.toRows)
private def box36647_8_gram651_run0 : Option (Grid 11) := box36647_8_gram651_run0Rows.map Grid.ofRows
private theorem box36647_8_gram651_run0_eq : (box36647_8_gram647_right.bind (run row36647Orientation.signs 5 0x71a2427642a5a2657652)) = box36647_8_gram651_run0 := by decide +kernel

private theorem box36647_8_gram651_run : box36647_8_gram647_right.bind (run row36647Orientation.signs 5 0x71a2427642a5a2657652) = box36647_8_gram651_run0 :=
  box36647_8_gram651_run0_eq

private def box36647_8_gram651_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram651_run0 0 0 4 5 (172840822932959) false).map Grid.toRows)
private def box36647_8_gram651_left : Option (Grid 11) := box36647_8_gram651_leftRows.map Grid.ofRows
private theorem box36647_8_gram651_left_eq : splitChild? row36647Orientation.signs box36647_8_gram651_run0 0 0 4 5 (172840822932959) false = box36647_8_gram651_left := by decide +kernel

private def box36647_8_gram651_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram651_run0 0 0 4 5 (172840822932959) true).map Grid.toRows)
private def box36647_8_gram651_right : Option (Grid 11) := box36647_8_gram651_rightRows.map Grid.ofRows
private theorem box36647_8_gram651_right_eq : splitChild? row36647Orientation.signs box36647_8_gram651_run0 0 0 4 5 (172840822932959) true = box36647_8_gram651_right := by decide +kernel

private def box36647_8_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram651_left.bind (run row36647Orientation.signs 6 0x647274627642425121a44251))).map Grid.toRows)
private def box36647_8_gram652_run0 : Option (Grid 11) := box36647_8_gram652_run0Rows.map Grid.ofRows
private theorem box36647_8_gram652_run0_eq : (box36647_8_gram651_left.bind (run row36647Orientation.signs 6 0x647274627642425121a44251)) = box36647_8_gram652_run0 := by decide +kernel

private theorem box36647_8_gram652_run : box36647_8_gram651_left.bind (run row36647Orientation.signs 6 0x647274627642425121a44251) = box36647_8_gram652_run0 :=
  box36647_8_gram652_run0_eq

def box36647_8_gram652 : Tree 11 := .close 6 0x647274627642425121a44251
private theorem box36647_8_gram652_checked : box36647_8_gram652.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram651_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram652_run (by decide +kernel)

private def box36647_8_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram651_right.bind (run row36647Orientation.signs 8 0xa264a254a45242a1a27121a47154a4517451))).map Grid.toRows)
private def box36647_8_gram653_run0 : Option (Grid 11) := box36647_8_gram653_run0Rows.map Grid.ofRows
private theorem box36647_8_gram653_run0_eq : (box36647_8_gram651_right.bind (run row36647Orientation.signs 8 0xa264a254a45242a1a27121a47154a4517451)) = box36647_8_gram653_run0 := by decide +kernel

private def box36647_8_gram653_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram653_run0.bind (run row36647Orientation.signs 1 0xa264))).map Grid.toRows)
private def box36647_8_gram653_run8 : Option (Grid 11) := box36647_8_gram653_run8Rows.map Grid.ofRows
private theorem box36647_8_gram653_run8_eq : (box36647_8_gram653_run0.bind (run row36647Orientation.signs 1 0xa264)) = box36647_8_gram653_run8 := by decide +kernel

private theorem box36647_8_gram653_run : box36647_8_gram651_right.bind (run row36647Orientation.signs 9 0xa264a254a45242a1a27121a47154a4517451) = box36647_8_gram653_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0xa264a254a45242a1a27121a47154a4517451 box36647_8_gram653_run0_eq (box36647_8_gram653_run8_eq)

def box36647_8_gram653 : Tree 11 := .close 9 0xa264a254a45242a1a27121a47154a4517451
private theorem box36647_8_gram653_checked : box36647_8_gram653.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram651_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram653_run (by decide +kernel)

def box36647_8_gram651 : Tree 11 := .split 5 0x71a2427642a5a2657652 4 5 (172840822932959) box36647_8_gram652 box36647_8_gram653
private theorem box36647_8_gram651_checked : box36647_8_gram651.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram647_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram651_run box36647_8_gram651_left_eq box36647_8_gram651_right_eq box36647_8_gram652_checked box36647_8_gram653_checked

def box36647_8_gram647 : Tree 11 := .split 0 0x0 5 6 (147595126341609) box36647_8_gram648 box36647_8_gram651
private theorem box36647_8_gram647_checked : box36647_8_gram647.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram646_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram647_run box36647_8_gram647_left_eq box36647_8_gram647_right_eq box36647_8_gram648_checked box36647_8_gram651_checked

private def box36647_8_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram646_right.bind (run row36647Orientation.signs 4 0x6194915495419564))).map Grid.toRows)
private def box36647_8_gram654_run0 : Option (Grid 11) := box36647_8_gram654_run0Rows.map Grid.ofRows
private theorem box36647_8_gram654_run0_eq : (box36647_8_gram646_right.bind (run row36647Orientation.signs 4 0x6194915495419564)) = box36647_8_gram654_run0 := by decide +kernel

private theorem box36647_8_gram654_run : box36647_8_gram646_right.bind (run row36647Orientation.signs 4 0x6194915495419564) = box36647_8_gram654_run0 :=
  box36647_8_gram654_run0_eq

private def box36647_8_gram654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram654_run0 0 0 5 6 (147595126341609) false).map Grid.toRows)
private def box36647_8_gram654_left : Option (Grid 11) := box36647_8_gram654_leftRows.map Grid.ofRows
private theorem box36647_8_gram654_left_eq : splitChild? row36647Orientation.signs box36647_8_gram654_run0 0 0 5 6 (147595126341609) false = box36647_8_gram654_left := by decide +kernel

private def box36647_8_gram654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram654_run0 0 0 5 6 (147595126341609) true).map Grid.toRows)
private def box36647_8_gram654_right : Option (Grid 11) := box36647_8_gram654_rightRows.map Grid.ofRows
private theorem box36647_8_gram654_right_eq : splitChild? row36647Orientation.signs box36647_8_gram654_run0 0 0 5 6 (147595126341609) true = box36647_8_gram654_right := by decide +kernel

private def box36647_8_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram654_left.bind (run row36647Orientation.signs 7 0xa054a4625462a46142a6a2656152))).map Grid.toRows)
private def box36647_8_gram655_run0 : Option (Grid 11) := box36647_8_gram655_run0Rows.map Grid.ofRows
private theorem box36647_8_gram655_run0_eq : (box36647_8_gram654_left.bind (run row36647Orientation.signs 7 0xa054a4625462a46142a6a2656152)) = box36647_8_gram655_run0 := by decide +kernel

private theorem box36647_8_gram655_run : box36647_8_gram654_left.bind (run row36647Orientation.signs 7 0xa054a4625462a46142a6a2656152) = box36647_8_gram655_run0 :=
  box36647_8_gram655_run0_eq

def box36647_8_gram655 : Tree 11 := .close 7 0xa054a4625462a46142a6a2656152
private theorem box36647_8_gram655_checked : box36647_8_gram655.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram654_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram655_run (by decide +kernel)

private def box36647_8_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram654_right.bind (run row36647Orientation.signs 8 0x76527642654242a14251427642a521a4a264746242a6a2657652))).map Grid.toRows)
private def box36647_8_gram656_run0 : Option (Grid 11) := box36647_8_gram656_run0Rows.map Grid.ofRows
private theorem box36647_8_gram656_run0_eq : (box36647_8_gram654_right.bind (run row36647Orientation.signs 8 0x76527642654242a14251427642a521a4a264746242a6a2657652)) = box36647_8_gram656_run0 := by decide +kernel

private def box36647_8_gram656_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram656_run0.bind (run row36647Orientation.signs 5 0x76527642654242a14251))).map Grid.toRows)
private def box36647_8_gram656_run8 : Option (Grid 11) := box36647_8_gram656_run8Rows.map Grid.ofRows
private theorem box36647_8_gram656_run8_eq : (box36647_8_gram656_run0.bind (run row36647Orientation.signs 5 0x76527642654242a14251)) = box36647_8_gram656_run8 := by decide +kernel

private theorem box36647_8_gram656_run : box36647_8_gram654_right.bind (run row36647Orientation.signs 13 0x76527642654242a14251427642a521a4a264746242a6a2657652) = box36647_8_gram656_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x76527642654242a14251427642a521a4a264746242a6a2657652 box36647_8_gram656_run0_eq (box36647_8_gram656_run8_eq)

def box36647_8_gram656 : Tree 11 := .close 13 0x76527642654242a14251427642a521a4a264746242a6a2657652
private theorem box36647_8_gram656_checked : box36647_8_gram656.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram654_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram656_run (by decide +kernel)

def box36647_8_gram654 : Tree 11 := .split 4 0x6194915495419564 5 6 (147595126341609) box36647_8_gram655 box36647_8_gram656
private theorem box36647_8_gram654_checked : box36647_8_gram654.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram646_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram654_run box36647_8_gram654_left_eq box36647_8_gram654_right_eq box36647_8_gram655_checked box36647_8_gram656_checked

def box36647_8_gram646 : Tree 11 := .split 14 0x42512150504140515041405150414051504140515041a45174514051 4 6 (-46612339976207) box36647_8_gram647 box36647_8_gram654
private theorem box36647_8_gram646_checked : box36647_8_gram646.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram636_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram646_run box36647_8_gram646_left_eq box36647_8_gram646_right_eq box36647_8_gram647_checked box36647_8_gram654_checked

def box36647_8_gram636 : Tree 11 := .split 0 0x0 4 5 (147595126341609) box36647_8_gram637 box36647_8_gram646
private theorem box36647_8_gram636_checked : box36647_8_gram636.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram624_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram636_run box36647_8_gram636_left_eq box36647_8_gram636_right_eq box36647_8_gram637_checked box36647_8_gram646_checked

def box36647_8_gram624 : Tree 11 := .split 0 0x0 5 6 (97103733158908) box36647_8_gram625 box36647_8_gram636
theorem box36647_8_gram624_checked : box36647_8_gram624.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram450_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram624_run box36647_8_gram624_left_eq box36647_8_gram624_right_eq box36647_8_gram625_checked box36647_8_gram636_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
