module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

/-! # Gram checks for row 36647 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_14_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram270_right.bind (run row36647Orientation.signs 4 0x6194915442a69564))).map Grid.toRows)
private def box36647_14_gram338_run0 : Option (Grid 11) := box36647_14_gram338_run0Rows.map Grid.ofRows
private theorem box36647_14_gram338_run0_eq : (box36647_14_gram270_right.bind (run row36647Orientation.signs 4 0x6194915442a69564)) = box36647_14_gram338_run0 := by decide +kernel

private theorem box36647_14_gram338_run : box36647_14_gram270_right.bind (run row36647Orientation.signs 4 0x6194915442a69564) = box36647_14_gram338_run0 :=
  box36647_14_gram338_run0_eq

private def box36647_14_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram338_run0 0 0 5 6 (77382656350752) false).map Grid.toRows)
private def box36647_14_gram338_left : Option (Grid 11) := box36647_14_gram338_leftRows.map Grid.ofRows
private theorem box36647_14_gram338_left_eq : splitChild? row36647Orientation.signs box36647_14_gram338_run0 0 0 5 6 (77382656350752) false = box36647_14_gram338_left := by decide +kernel

private def box36647_14_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram338_run0 0 0 5 6 (77382656350752) true).map Grid.toRows)
private def box36647_14_gram338_right : Option (Grid 11) := box36647_14_gram338_rightRows.map Grid.ofRows
private theorem box36647_14_gram338_right_eq : splitChild? row36647Orientation.signs box36647_14_gram338_run0 0 0 5 6 (77382656350752) true = box36647_14_gram338_right := by decide +kernel

private def box36647_14_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram338_left.bind (run row36647Orientation.signs 8 0x54624251546254616152425121a642656154))).map Grid.toRows)
private def box36647_14_gram339_run0 : Option (Grid 11) := box36647_14_gram339_run0Rows.map Grid.ofRows
private theorem box36647_14_gram339_run0_eq : (box36647_14_gram338_left.bind (run row36647Orientation.signs 8 0x54624251546254616152425121a642656154)) = box36647_14_gram339_run0 := by decide +kernel

private def box36647_14_gram339_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram339_run0.bind (run row36647Orientation.signs 1 0x5462))).map Grid.toRows)
private def box36647_14_gram339_run8 : Option (Grid 11) := box36647_14_gram339_run8Rows.map Grid.ofRows
private theorem box36647_14_gram339_run8_eq : (box36647_14_gram339_run0.bind (run row36647Orientation.signs 1 0x5462)) = box36647_14_gram339_run8 := by decide +kernel

private theorem box36647_14_gram339_run : box36647_14_gram338_left.bind (run row36647Orientation.signs 9 0x54624251546254616152425121a642656154) = box36647_14_gram339_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x54624251546254616152425121a642656154 box36647_14_gram339_run0_eq (box36647_14_gram339_run8_eq)

def box36647_14_gram339 : Tree 11 := .close 9 0x54624251546254616152425121a642656154
private theorem box36647_14_gram339_checked : box36647_14_gram339.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram338_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram339_run (by decide +kernel)

private def box36647_14_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram338_right.bind (run row36647Orientation.signs 8 0x6542425142a62154a452425121a642656194915442a6a2659564))).map Grid.toRows)
private def box36647_14_gram340_run0 : Option (Grid 11) := box36647_14_gram340_run0Rows.map Grid.ofRows
private theorem box36647_14_gram340_run0_eq : (box36647_14_gram338_right.bind (run row36647Orientation.signs 8 0x6542425142a62154a452425121a642656194915442a6a2659564)) = box36647_14_gram340_run0 := by decide +kernel

private def box36647_14_gram340_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram340_run0.bind (run row36647Orientation.signs 5 0x6542425142a62154a452))).map Grid.toRows)
private def box36647_14_gram340_run8 : Option (Grid 11) := box36647_14_gram340_run8Rows.map Grid.ofRows
private theorem box36647_14_gram340_run8_eq : (box36647_14_gram340_run0.bind (run row36647Orientation.signs 5 0x6542425142a62154a452)) = box36647_14_gram340_run8 := by decide +kernel

private theorem box36647_14_gram340_run : box36647_14_gram338_right.bind (run row36647Orientation.signs 13 0x6542425142a62154a452425121a642656194915442a6a2659564) = box36647_14_gram340_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x6542425142a62154a452425121a642656194915442a6a2659564 box36647_14_gram340_run0_eq (box36647_14_gram340_run8_eq)

def box36647_14_gram340 : Tree 11 := .close 13 0x6542425142a62154a452425121a642656194915442a6a2659564
private theorem box36647_14_gram340_checked : box36647_14_gram340.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram338_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram340_run (by decide +kernel)

def box36647_14_gram338 : Tree 11 := .split 4 0x6194915442a69564 5 6 (77382656350752) box36647_14_gram339 box36647_14_gram340
theorem box36647_14_gram338_checked : box36647_14_gram338.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram270_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram338_run box36647_14_gram338_left_eq box36647_14_gram338_right_eq box36647_14_gram339_checked box36647_14_gram340_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
