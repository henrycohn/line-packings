module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.Bounds

/-! # Gram checks for row 36647 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_6_gram485_run : box36647_6_gram463_right.bind (run row36647Orientation.signs 0 0x0) = box36647_6_gram463_right :=
  run_from_zero row36647Orientation.signs 0 box36647_6_gram463_right

private def box36647_6_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram463_right 0 0 4 5 (120908491555488) false).map Grid.toRows)
private def box36647_6_gram485_left : Option (Grid 11) := box36647_6_gram485_leftRows.map Grid.ofRows
private theorem box36647_6_gram485_left_eq : splitChild? row36647Orientation.signs box36647_6_gram463_right 0 0 4 5 (120908491555488) false = box36647_6_gram485_left := by decide +kernel

private def box36647_6_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram463_right 0 0 4 5 (120908491555488) true).map Grid.toRows)
private def box36647_6_gram485_right : Option (Grid 11) := box36647_6_gram485_rightRows.map Grid.ofRows
private theorem box36647_6_gram485_right_eq : splitChild? row36647Orientation.signs box36647_6_gram463_right 0 0 4 5 (120908491555488) true = box36647_6_gram485_right := by decide +kernel

private def box36647_6_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram485_left.bind (run row36647Orientation.signs 1 0xa451))).map Grid.toRows)
private def box36647_6_gram486_run0 : Option (Grid 11) := box36647_6_gram486_run0Rows.map Grid.ofRows
private theorem box36647_6_gram486_run0_eq : (box36647_6_gram485_left.bind (run row36647Orientation.signs 1 0xa451)) = box36647_6_gram486_run0 := by decide +kernel

private theorem box36647_6_gram486_run : box36647_6_gram485_left.bind (run row36647Orientation.signs 1 0xa451) = box36647_6_gram486_run0 :=
  box36647_6_gram486_run0_eq

private def box36647_6_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram486_run0 0 0 4 6 (-120908491555489) false).map Grid.toRows)
private def box36647_6_gram486_left : Option (Grid 11) := box36647_6_gram486_leftRows.map Grid.ofRows
private theorem box36647_6_gram486_left_eq : splitChild? row36647Orientation.signs box36647_6_gram486_run0 0 0 4 6 (-120908491555489) false = box36647_6_gram486_left := by decide +kernel

private def box36647_6_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram486_run0 0 0 4 6 (-120908491555489) true).map Grid.toRows)
private def box36647_6_gram486_right : Option (Grid 11) := box36647_6_gram486_rightRows.map Grid.ofRows
private theorem box36647_6_gram486_right_eq : splitChild? row36647Orientation.signs box36647_6_gram486_run0 0 0 4 6 (-120908491555489) true = box36647_6_gram486_right := by decide +kernel

private def box36647_6_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram486_left.bind (run row36647Orientation.signs 4 0x61949154a9649564))).map Grid.toRows)
private def box36647_6_gram487_run0 : Option (Grid 11) := box36647_6_gram487_run0Rows.map Grid.ofRows
private theorem box36647_6_gram487_run0_eq : (box36647_6_gram486_left.bind (run row36647Orientation.signs 4 0x61949154a9649564)) = box36647_6_gram487_run0 := by decide +kernel

private theorem box36647_6_gram487_run : box36647_6_gram486_left.bind (run row36647Orientation.signs 4 0x61949154a9649564) = box36647_6_gram487_run0 :=
  box36647_6_gram487_run0_eq

private def box36647_6_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram487_run0 0 0 5 6 (120908491555488) false).map Grid.toRows)
private def box36647_6_gram487_left : Option (Grid 11) := box36647_6_gram487_leftRows.map Grid.ofRows
private theorem box36647_6_gram487_left_eq : splitChild? row36647Orientation.signs box36647_6_gram487_run0 0 0 5 6 (120908491555488) false = box36647_6_gram487_left := by decide +kernel

private def box36647_6_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram487_run0 0 0 5 6 (120908491555488) true).map Grid.toRows)
private def box36647_6_gram487_right : Option (Grid 11) := box36647_6_gram487_rightRows.map Grid.ofRows
private theorem box36647_6_gram487_right_eq : splitChild? row36647Orientation.signs box36647_6_gram487_run0 0 0 5 6 (120908491555488) true = box36647_6_gram487_right := by decide +kernel

private def box36647_6_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram487_left.bind (run row36647Orientation.signs 5 0x6542425142a621a6a265))).map Grid.toRows)
private def box36647_6_gram488_run0 : Option (Grid 11) := box36647_6_gram488_run0Rows.map Grid.ofRows
private theorem box36647_6_gram488_run0_eq : (box36647_6_gram487_left.bind (run row36647Orientation.signs 5 0x6542425142a621a6a265)) = box36647_6_gram488_run0 := by decide +kernel

private theorem box36647_6_gram488_run : box36647_6_gram487_left.bind (run row36647Orientation.signs 5 0x6542425142a621a6a265) = box36647_6_gram488_run0 :=
  box36647_6_gram488_run0_eq

def box36647_6_gram488 : Tree 11 := .close 5 0x6542425142a621a6a265
private theorem box36647_6_gram488_checked : box36647_6_gram488.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram487_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram488_run (by decide +kernel)

private def box36647_6_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram487_right.bind (run row36647Orientation.signs 8 0x425121a9429692a4a964a462a452425121a942a69276a2657652))).map Grid.toRows)
private def box36647_6_gram489_run0 : Option (Grid 11) := box36647_6_gram489_run0Rows.map Grid.ofRows
private theorem box36647_6_gram489_run0_eq : (box36647_6_gram487_right.bind (run row36647Orientation.signs 8 0x425121a9429692a4a964a462a452425121a942a69276a2657652)) = box36647_6_gram489_run0 := by decide +kernel

private def box36647_6_gram489_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram489_run0.bind (run row36647Orientation.signs 5 0x425121a9429692a4a964))).map Grid.toRows)
private def box36647_6_gram489_run8 : Option (Grid 11) := box36647_6_gram489_run8Rows.map Grid.ofRows
private theorem box36647_6_gram489_run8_eq : (box36647_6_gram489_run0.bind (run row36647Orientation.signs 5 0x425121a9429692a4a964)) = box36647_6_gram489_run8 := by decide +kernel

private theorem box36647_6_gram489_run : box36647_6_gram487_right.bind (run row36647Orientation.signs 13 0x425121a9429692a4a964a462a452425121a942a69276a2657652) = box36647_6_gram489_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x425121a9429692a4a964a462a452425121a942a69276a2657652 box36647_6_gram489_run0_eq (box36647_6_gram489_run8_eq)

def box36647_6_gram489 : Tree 11 := .close 13 0x425121a9429692a4a964a462a452425121a942a69276a2657652
private theorem box36647_6_gram489_checked : box36647_6_gram489.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram487_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram489_run (by decide +kernel)

def box36647_6_gram487 : Tree 11 := .split 4 0x61949154a9649564 5 6 (120908491555488) box36647_6_gram488 box36647_6_gram489
private theorem box36647_6_gram487_checked : box36647_6_gram487.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram486_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram487_run box36647_6_gram487_left_eq box36647_6_gram487_right_eq box36647_6_gram488_checked box36647_6_gram489_checked

private def box36647_6_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram486_right.bind (run row36647Orientation.signs 8 0x6542425121a642656194915442a6a4659564))).map Grid.toRows)
private def box36647_6_gram490_run0 : Option (Grid 11) := box36647_6_gram490_run0Rows.map Grid.ofRows
private theorem box36647_6_gram490_run0_eq : (box36647_6_gram486_right.bind (run row36647Orientation.signs 8 0x6542425121a642656194915442a6a4659564)) = box36647_6_gram490_run0 := by decide +kernel

private def box36647_6_gram490_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram490_run0.bind (run row36647Orientation.signs 1 0x6542))).map Grid.toRows)
private def box36647_6_gram490_run8 : Option (Grid 11) := box36647_6_gram490_run8Rows.map Grid.ofRows
private theorem box36647_6_gram490_run8_eq : (box36647_6_gram490_run0.bind (run row36647Orientation.signs 1 0x6542)) = box36647_6_gram490_run8 := by decide +kernel

private theorem box36647_6_gram490_run : box36647_6_gram486_right.bind (run row36647Orientation.signs 9 0x6542425121a642656194915442a6a4659564) = box36647_6_gram490_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x6542425121a642656194915442a6a4659564 box36647_6_gram490_run0_eq (box36647_6_gram490_run8_eq)

def box36647_6_gram490 : Tree 11 := .close 9 0x6542425121a642656194915442a6a4659564
private theorem box36647_6_gram490_checked : box36647_6_gram490.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram486_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram490_run (by decide +kernel)

def box36647_6_gram486 : Tree 11 := .split 1 0xa451 4 6 (-120908491555489) box36647_6_gram487 box36647_6_gram490
private theorem box36647_6_gram486_checked : box36647_6_gram486.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram485_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram486_run box36647_6_gram486_left_eq box36647_6_gram486_right_eq box36647_6_gram487_checked box36647_6_gram490_checked

private def box36647_6_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram485_right.bind (run row36647Orientation.signs 2 0x9154a451))).map Grid.toRows)
private def box36647_6_gram491_run0 : Option (Grid 11) := box36647_6_gram491_run0Rows.map Grid.ofRows
private theorem box36647_6_gram491_run0_eq : (box36647_6_gram485_right.bind (run row36647Orientation.signs 2 0x9154a451)) = box36647_6_gram491_run0 := by decide +kernel

private theorem box36647_6_gram491_run : box36647_6_gram485_right.bind (run row36647Orientation.signs 2 0x9154a451) = box36647_6_gram491_run0 :=
  box36647_6_gram491_run0_eq

private def box36647_6_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram491_run0 0 0 4 6 (-120908491555489) false).map Grid.toRows)
private def box36647_6_gram491_left : Option (Grid 11) := box36647_6_gram491_leftRows.map Grid.ofRows
private theorem box36647_6_gram491_left_eq : splitChild? row36647Orientation.signs box36647_6_gram491_run0 0 0 4 6 (-120908491555489) false = box36647_6_gram491_left := by decide +kernel

private def box36647_6_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram491_run0 0 0 4 6 (-120908491555489) true).map Grid.toRows)
private def box36647_6_gram491_right : Option (Grid 11) := box36647_6_gram491_rightRows.map Grid.ofRows
private theorem box36647_6_gram491_right_eq : splitChild? row36647Orientation.signs box36647_6_gram491_run0 0 0 4 6 (-120908491555489) true = box36647_6_gram491_right := by decide +kernel

private def box36647_6_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram491_left.bind (run row36647Orientation.signs 8 0x964292a1a961425121a9429692a46184a2649164a462a4526152a961425181a921a9429661949164615292a1a96121a961949154615221a9a96498649564))).map Grid.toRows)
private def box36647_6_gram492_run0 : Option (Grid 11) := box36647_6_gram492_run0Rows.map Grid.ofRows
private theorem box36647_6_gram492_run0_eq : (box36647_6_gram491_left.bind (run row36647Orientation.signs 8 0x964292a1a961425121a9429692a46184a2649164a462a4526152a961425181a921a9429661949164615292a1a96121a961949154615221a9a96498649564)) = box36647_6_gram492_run0 := by decide +kernel

private def box36647_6_gram492_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram492_run0.bind (run row36647Orientation.signs 8 0x964292a1a961425121a9429692a46184a2649164a462a4526152a961425181a921a9429661949164615292a1a961))).map Grid.toRows)
private def box36647_6_gram492_run8 : Option (Grid 11) := box36647_6_gram492_run8Rows.map Grid.ofRows
private theorem box36647_6_gram492_run8_eq : (box36647_6_gram492_run0.bind (run row36647Orientation.signs 8 0x964292a1a961425121a9429692a46184a2649164a462a4526152a961425181a921a9429661949164615292a1a961)) = box36647_6_gram492_run8 := by decide +kernel

private def box36647_6_gram492_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram492_run8.bind (run row36647Orientation.signs 8 0x964292a1a961425121a9429692a46184a2649164a462a4526152a9614251))).map Grid.toRows)
private def box36647_6_gram492_run16 : Option (Grid 11) := box36647_6_gram492_run16Rows.map Grid.ofRows
private theorem box36647_6_gram492_run16_eq : (box36647_6_gram492_run8.bind (run row36647Orientation.signs 8 0x964292a1a961425121a9429692a46184a2649164a462a4526152a9614251)) = box36647_6_gram492_run16 := by decide +kernel

private def box36647_6_gram492_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram492_run16.bind (run row36647Orientation.signs 7 0x964292a1a961425121a9429692a4))).map Grid.toRows)
private def box36647_6_gram492_run24 : Option (Grid 11) := box36647_6_gram492_run24Rows.map Grid.ofRows
private theorem box36647_6_gram492_run24_eq : (box36647_6_gram492_run16.bind (run row36647Orientation.signs 7 0x964292a1a961425121a9429692a4)) = box36647_6_gram492_run24 := by decide +kernel

private theorem box36647_6_gram492_run : box36647_6_gram491_left.bind (run row36647Orientation.signs 31 0x964292a1a961425121a9429692a46184a2649164a462a4526152a961425181a921a9429661949164615292a1a96121a961949154615221a9a96498649564) = box36647_6_gram492_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x964292a1a961425121a9429692a46184a2649164a462a4526152a961425181a921a9429661949164615292a1a96121a961949154615221a9a96498649564 box36647_6_gram492_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x964292a1a961425121a9429692a46184a2649164a462a4526152a961425181a921a9429661949164615292a1a961 box36647_6_gram492_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x964292a1a961425121a9429692a46184a2649164a462a4526152a9614251 box36647_6_gram492_run16_eq (box36647_6_gram492_run24_eq)))

def box36647_6_gram492 : Tree 11 := .close 31 0x964292a1a961425121a9429692a46184a2649164a462a4526152a961425181a921a9429661949164615292a1a96121a961949154615221a9a96498649564
private theorem box36647_6_gram492_checked : box36647_6_gram492.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram491_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram492_run (by decide +kernel)

private def box36647_6_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram491_right.bind (run row36647Orientation.signs 8 0xa294a264a462a961425121a6619491649154615221a942a66194a9649564))).map Grid.toRows)
private def box36647_6_gram493_run0 : Option (Grid 11) := box36647_6_gram493_run0Rows.map Grid.ofRows
private theorem box36647_6_gram493_run0_eq : (box36647_6_gram491_right.bind (run row36647Orientation.signs 8 0xa294a264a462a961425121a6619491649154615221a942a66194a9649564)) = box36647_6_gram493_run0 := by decide +kernel

private def box36647_6_gram493_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram493_run0.bind (run row36647Orientation.signs 7 0xa294a264a462a961425121a66194))).map Grid.toRows)
private def box36647_6_gram493_run8 : Option (Grid 11) := box36647_6_gram493_run8Rows.map Grid.ofRows
private theorem box36647_6_gram493_run8_eq : (box36647_6_gram493_run0.bind (run row36647Orientation.signs 7 0xa294a264a462a961425121a66194)) = box36647_6_gram493_run8 := by decide +kernel

private theorem box36647_6_gram493_run : box36647_6_gram491_right.bind (run row36647Orientation.signs 15 0xa294a264a462a961425121a6619491649154615221a942a66194a9649564) = box36647_6_gram493_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0xa294a264a462a961425121a6619491649154615221a942a66194a9649564 box36647_6_gram493_run0_eq (box36647_6_gram493_run8_eq)

def box36647_6_gram493 : Tree 11 := .close 15 0xa294a264a462a961425121a6619491649154615221a942a66194a9649564
private theorem box36647_6_gram493_checked : box36647_6_gram493.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram491_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram493_run (by decide +kernel)

def box36647_6_gram491 : Tree 11 := .split 2 0x9154a451 4 6 (-120908491555489) box36647_6_gram492 box36647_6_gram493
private theorem box36647_6_gram491_checked : box36647_6_gram491.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram485_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram491_run box36647_6_gram491_left_eq box36647_6_gram491_right_eq box36647_6_gram492_checked box36647_6_gram493_checked

def box36647_6_gram485 : Tree 11 := .split 0 0x0 4 5 (120908491555488) box36647_6_gram486 box36647_6_gram491
theorem box36647_6_gram485_checked : box36647_6_gram485.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram463_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram485_run box36647_6_gram485_left_eq box36647_6_gram485_right_eq box36647_6_gram486_checked box36647_6_gram491_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
