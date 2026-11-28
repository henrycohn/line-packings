module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

/-! # Gram checks for row 36647 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_10_gram490_run : box36647_10_gram464_right.bind (run row36647Orientation.signs 0 0x0) = box36647_10_gram464_right :=
  run_from_zero row36647Orientation.signs 0 box36647_10_gram464_right

private def box36647_10_gram490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram464_right 0 0 5 6 (123794306852360) false).map Grid.toRows)
private def box36647_10_gram490_left : Option (Grid 11) := box36647_10_gram490_leftRows.map Grid.ofRows
private theorem box36647_10_gram490_left_eq : splitChild? row36647Orientation.signs box36647_10_gram464_right 0 0 5 6 (123794306852360) false = box36647_10_gram490_left := by decide +kernel

private def box36647_10_gram490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram464_right 0 0 5 6 (123794306852360) true).map Grid.toRows)
private def box36647_10_gram490_right : Option (Grid 11) := box36647_10_gram490_rightRows.map Grid.ofRows
private theorem box36647_10_gram490_right_eq : splitChild? row36647Orientation.signs box36647_10_gram464_right 0 0 5 6 (123794306852360) true = box36647_10_gram490_right := by decide +kernel

private def box36647_10_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram490_left.bind (run row36647Orientation.signs 3 0x42a6a2659564))).map Grid.toRows)
private def box36647_10_gram491_run0 : Option (Grid 11) := box36647_10_gram491_run0Rows.map Grid.ofRows
private theorem box36647_10_gram491_run0_eq : (box36647_10_gram490_left.bind (run row36647Orientation.signs 3 0x42a6a2659564)) = box36647_10_gram491_run0 := by decide +kernel

private theorem box36647_10_gram491_run : box36647_10_gram490_left.bind (run row36647Orientation.signs 3 0x42a6a2659564) = box36647_10_gram491_run0 :=
  box36647_10_gram491_run0_eq

private def box36647_10_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram491_run0 0 0 4 5 (86218335450390) false).map Grid.toRows)
private def box36647_10_gram491_left : Option (Grid 11) := box36647_10_gram491_leftRows.map Grid.ofRows
private theorem box36647_10_gram491_left_eq : splitChild? row36647Orientation.signs box36647_10_gram491_run0 0 0 4 5 (86218335450390) false = box36647_10_gram491_left := by decide +kernel

private def box36647_10_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram491_run0 0 0 4 5 (86218335450390) true).map Grid.toRows)
private def box36647_10_gram491_right : Option (Grid 11) := box36647_10_gram491_rightRows.map Grid.ofRows
private theorem box36647_10_gram491_right_eq : splitChild? row36647Orientation.signs box36647_10_gram491_run0 0 0 4 5 (86218335450390) true = box36647_10_gram491_right := by decide +kernel

private def box36647_10_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram491_left.bind (run row36647Orientation.signs 6 0x6542425121a6426561949154))).map Grid.toRows)
private def box36647_10_gram492_run0 : Option (Grid 11) := box36647_10_gram492_run0Rows.map Grid.ofRows
private theorem box36647_10_gram492_run0_eq : (box36647_10_gram491_left.bind (run row36647Orientation.signs 6 0x6542425121a6426561949154)) = box36647_10_gram492_run0 := by decide +kernel

private theorem box36647_10_gram492_run : box36647_10_gram491_left.bind (run row36647Orientation.signs 6 0x6542425121a6426561949154) = box36647_10_gram492_run0 :=
  box36647_10_gram492_run0_eq

def box36647_10_gram492 : Tree 11 := .close 6 0x6542425121a6426561949154
private theorem box36647_10_gram492_checked : box36647_10_gram492.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram491_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram492_run (by decide +kernel)

private def box36647_10_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram491_right.bind (run row36647Orientation.signs 8 0x654242512154425121a6426561949154))).map Grid.toRows)
private def box36647_10_gram493_run0 : Option (Grid 11) := box36647_10_gram493_run0Rows.map Grid.ofRows
private theorem box36647_10_gram493_run0_eq : (box36647_10_gram491_right.bind (run row36647Orientation.signs 8 0x654242512154425121a6426561949154)) = box36647_10_gram493_run0 := by decide +kernel

private theorem box36647_10_gram493_run : box36647_10_gram491_right.bind (run row36647Orientation.signs 8 0x654242512154425121a6426561949154) = box36647_10_gram493_run0 :=
  box36647_10_gram493_run0_eq

def box36647_10_gram493 : Tree 11 := .close 8 0x654242512154425121a6426561949154
private theorem box36647_10_gram493_checked : box36647_10_gram493.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram491_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram493_run (by decide +kernel)

def box36647_10_gram491 : Tree 11 := .split 3 0x42a6a2659564 4 5 (86218335450390) box36647_10_gram492 box36647_10_gram493
private theorem box36647_10_gram491_checked : box36647_10_gram491.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram490_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram491_run box36647_10_gram491_left_eq box36647_10_gram491_right_eq box36647_10_gram492_checked box36647_10_gram493_checked

private def box36647_10_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram490_right.bind (run row36647Orientation.signs 8 0x429692a1a964a452429692a1a964a45291546152425142a6927621a5a26595647652))).map Grid.toRows)
private def box36647_10_gram494_run0 : Option (Grid 11) := box36647_10_gram494_run0Rows.map Grid.ofRows
private theorem box36647_10_gram494_run0_eq : (box36647_10_gram490_right.bind (run row36647Orientation.signs 8 0x429692a1a964a452429692a1a964a45291546152425142a6927621a5a26595647652)) = box36647_10_gram494_run0 := by decide +kernel

private def box36647_10_gram494_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram494_run0.bind (run row36647Orientation.signs 8 0x429692a1a964a452429692a1a964a4529154))).map Grid.toRows)
private def box36647_10_gram494_run8 : Option (Grid 11) := box36647_10_gram494_run8Rows.map Grid.ofRows
private theorem box36647_10_gram494_run8_eq : (box36647_10_gram494_run0.bind (run row36647Orientation.signs 8 0x429692a1a964a452429692a1a964a4529154)) = box36647_10_gram494_run8 := by decide +kernel

private def box36647_10_gram494_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram494_run8.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_10_gram494_run16 : Option (Grid 11) := box36647_10_gram494_run16Rows.map Grid.ofRows
private theorem box36647_10_gram494_run16_eq : (box36647_10_gram494_run8.bind (run row36647Orientation.signs 1 0x4296)) = box36647_10_gram494_run16 := by decide +kernel

private theorem box36647_10_gram494_run : box36647_10_gram490_right.bind (run row36647Orientation.signs 17 0x429692a1a964a452429692a1a964a45291546152425142a6927621a5a26595647652) = box36647_10_gram494_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x429692a1a964a452429692a1a964a45291546152425142a6927621a5a26595647652 box36647_10_gram494_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x429692a1a964a452429692a1a964a4529154 box36647_10_gram494_run8_eq (box36647_10_gram494_run16_eq))

private def box36647_10_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram494_run16 0 0 4 5 (86218335450390) false).map Grid.toRows)
private def box36647_10_gram494_left : Option (Grid 11) := box36647_10_gram494_leftRows.map Grid.ofRows
private theorem box36647_10_gram494_left_eq : splitChild? row36647Orientation.signs box36647_10_gram494_run16 0 0 4 5 (86218335450390) false = box36647_10_gram494_left := by decide +kernel

private def box36647_10_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram494_run16 0 0 4 5 (86218335450390) true).map Grid.toRows)
private def box36647_10_gram494_right : Option (Grid 11) := box36647_10_gram494_rightRows.map Grid.ofRows
private theorem box36647_10_gram494_right_eq : splitChild? row36647Orientation.signs box36647_10_gram494_run16 0 0 4 5 (86218335450390) true = box36647_10_gram494_right := by decide +kernel

private def box36647_10_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram494_left.bind (run row36647Orientation.signs 8 0x42969264429692a4a462a452425121a9429692a1a9616194a9649154a4524251))).map Grid.toRows)
private def box36647_10_gram495_run0 : Option (Grid 11) := box36647_10_gram495_run0Rows.map Grid.ofRows
private theorem box36647_10_gram495_run0_eq : (box36647_10_gram494_left.bind (run row36647Orientation.signs 8 0x42969264429692a4a462a452425121a9429692a1a9616194a9649154a4524251)) = box36647_10_gram495_run0 := by decide +kernel

private def box36647_10_gram495_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram495_run0.bind (run row36647Orientation.signs 8 0x42969264429692a4a462a452425121a9))).map Grid.toRows)
private def box36647_10_gram495_run8 : Option (Grid 11) := box36647_10_gram495_run8Rows.map Grid.ofRows
private theorem box36647_10_gram495_run8_eq : (box36647_10_gram495_run0.bind (run row36647Orientation.signs 8 0x42969264429692a4a462a452425121a9)) = box36647_10_gram495_run8 := by decide +kernel

private theorem box36647_10_gram495_run : box36647_10_gram494_left.bind (run row36647Orientation.signs 16 0x42969264429692a4a462a452425121a9429692a1a9616194a9649154a4524251) = box36647_10_gram495_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x42969264429692a4a462a452425121a9429692a1a9616194a9649154a4524251 box36647_10_gram495_run0_eq (box36647_10_gram495_run8_eq)

def box36647_10_gram495 : Tree 11 := .close 16 0x42969264429692a4a462a452425121a9429692a1a9616194a9649154a4524251
private theorem box36647_10_gram495_checked : box36647_10_gram495.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram494_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram495_run (by decide +kernel)

private def box36647_10_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram494_right.bind (run row36647Orientation.signs 8 0x42969264429692a1a961425121a961949154a9616194a96495649154a452))).map Grid.toRows)
private def box36647_10_gram496_run0 : Option (Grid 11) := box36647_10_gram496_run0Rows.map Grid.ofRows
private theorem box36647_10_gram496_run0_eq : (box36647_10_gram494_right.bind (run row36647Orientation.signs 8 0x42969264429692a1a961425121a961949154a9616194a96495649154a452)) = box36647_10_gram496_run0 := by decide +kernel

private def box36647_10_gram496_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram496_run0.bind (run row36647Orientation.signs 7 0x42969264429692a1a961425121a9))).map Grid.toRows)
private def box36647_10_gram496_run8 : Option (Grid 11) := box36647_10_gram496_run8Rows.map Grid.ofRows
private theorem box36647_10_gram496_run8_eq : (box36647_10_gram496_run0.bind (run row36647Orientation.signs 7 0x42969264429692a1a961425121a9)) = box36647_10_gram496_run8 := by decide +kernel

private theorem box36647_10_gram496_run : box36647_10_gram494_right.bind (run row36647Orientation.signs 15 0x42969264429692a1a961425121a961949154a9616194a96495649154a452) = box36647_10_gram496_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x42969264429692a1a961425121a961949154a9616194a96495649154a452 box36647_10_gram496_run0_eq (box36647_10_gram496_run8_eq)

def box36647_10_gram496 : Tree 11 := .close 15 0x42969264429692a1a961425121a961949154a9616194a96495649154a452
private theorem box36647_10_gram496_checked : box36647_10_gram496.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram494_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram496_run (by decide +kernel)

def box36647_10_gram494 : Tree 11 := .split 17 0x429692a1a964a452429692a1a964a45291546152425142a6927621a5a26595647652 4 5 (86218335450390) box36647_10_gram495 box36647_10_gram496
private theorem box36647_10_gram494_checked : box36647_10_gram494.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram490_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram494_run box36647_10_gram494_left_eq box36647_10_gram494_right_eq box36647_10_gram495_checked box36647_10_gram496_checked

def box36647_10_gram490 : Tree 11 := .split 0 0x0 5 6 (123794306852360) box36647_10_gram491 box36647_10_gram494
theorem box36647_10_gram490_checked : box36647_10_gram490.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram464_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram490_run box36647_10_gram490_left_eq box36647_10_gram490_right_eq box36647_10_gram491_checked box36647_10_gram494_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
