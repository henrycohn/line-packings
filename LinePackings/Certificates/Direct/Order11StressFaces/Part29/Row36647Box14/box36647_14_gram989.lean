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
private theorem box36647_14_gram989_run : box36647_14_gram943_right.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram943_right :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram943_right

private def box36647_14_gram989_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram943_right 0 0 5 6 (77382656350752) false).map Grid.toRows)
private def box36647_14_gram989_left : Option (Grid 11) := box36647_14_gram989_leftRows.map Grid.ofRows
private theorem box36647_14_gram989_left_eq : splitChild? row36647Orientation.signs box36647_14_gram943_right 0 0 5 6 (77382656350752) false = box36647_14_gram989_left := by decide +kernel

private def box36647_14_gram989_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram943_right 0 0 5 6 (77382656350752) true).map Grid.toRows)
private def box36647_14_gram989_right : Option (Grid 11) := box36647_14_gram989_rightRows.map Grid.ofRows
private theorem box36647_14_gram989_right_eq : splitChild? row36647Orientation.signs box36647_14_gram943_right 0 0 5 6 (77382656350752) true = box36647_14_gram989_right := by decide +kernel

private def box36647_14_gram990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram989_left.bind (run row36647Orientation.signs 5 0x6194915442a6a2659564))).map Grid.toRows)
private def box36647_14_gram990_run0 : Option (Grid 11) := box36647_14_gram990_run0Rows.map Grid.ofRows
private theorem box36647_14_gram990_run0_eq : (box36647_14_gram989_left.bind (run row36647Orientation.signs 5 0x6194915442a6a2659564)) = box36647_14_gram990_run0 := by decide +kernel

private theorem box36647_14_gram990_run : box36647_14_gram989_left.bind (run row36647Orientation.signs 5 0x6194915442a6a2659564) = box36647_14_gram990_run0 :=
  box36647_14_gram990_run0_eq

private def box36647_14_gram990_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram990_run0 0 0 4 5 (114367572421611) false).map Grid.toRows)
private def box36647_14_gram990_left : Option (Grid 11) := box36647_14_gram990_leftRows.map Grid.ofRows
private theorem box36647_14_gram990_left_eq : splitChild? row36647Orientation.signs box36647_14_gram990_run0 0 0 4 5 (114367572421611) false = box36647_14_gram990_left := by decide +kernel

private def box36647_14_gram990_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram990_run0 0 0 4 5 (114367572421611) true).map Grid.toRows)
private def box36647_14_gram990_right : Option (Grid 11) := box36647_14_gram990_rightRows.map Grid.ofRows
private theorem box36647_14_gram990_right_eq : splitChild? row36647Orientation.signs box36647_14_gram990_run0 0 0 4 5 (114367572421611) true = box36647_14_gram990_right := by decide +kernel

private def box36647_14_gram991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram990_left.bind (run row36647Orientation.signs 5 0x5462425121a642656154))).map Grid.toRows)
private def box36647_14_gram991_run0 : Option (Grid 11) := box36647_14_gram991_run0Rows.map Grid.ofRows
private theorem box36647_14_gram991_run0_eq : (box36647_14_gram990_left.bind (run row36647Orientation.signs 5 0x5462425121a642656154)) = box36647_14_gram991_run0 := by decide +kernel

private theorem box36647_14_gram991_run : box36647_14_gram990_left.bind (run row36647Orientation.signs 5 0x5462425121a642656154) = box36647_14_gram991_run0 :=
  box36647_14_gram991_run0_eq

def box36647_14_gram991 : Tree 11 := .close 5 0x5462425121a642656154
private theorem box36647_14_gram991_checked : box36647_14_gram991.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram990_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram991_run (by decide +kernel)

private def box36647_14_gram992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram990_right.bind (run row36647Orientation.signs 8 0x654161526542425142a621a6a4656154))).map Grid.toRows)
private def box36647_14_gram992_run0 : Option (Grid 11) := box36647_14_gram992_run0Rows.map Grid.ofRows
private theorem box36647_14_gram992_run0_eq : (box36647_14_gram990_right.bind (run row36647Orientation.signs 8 0x654161526542425142a621a6a4656154)) = box36647_14_gram992_run0 := by decide +kernel

private theorem box36647_14_gram992_run : box36647_14_gram990_right.bind (run row36647Orientation.signs 8 0x654161526542425142a621a6a4656154) = box36647_14_gram992_run0 :=
  box36647_14_gram992_run0_eq

def box36647_14_gram992 : Tree 11 := .close 8 0x654161526542425142a621a6a4656154
private theorem box36647_14_gram992_checked : box36647_14_gram992.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram990_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram992_run (by decide +kernel)

def box36647_14_gram990 : Tree 11 := .split 5 0x6194915442a6a2659564 4 5 (114367572421611) box36647_14_gram991 box36647_14_gram992
private theorem box36647_14_gram990_checked : box36647_14_gram990.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram989_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram990_run box36647_14_gram990_left_eq box36647_14_gram990_right_eq box36647_14_gram991_checked box36647_14_gram992_checked

private def box36647_14_gram993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram989_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_14_gram993_run0 : Option (Grid 11) := box36647_14_gram993_run0Rows.map Grid.ofRows
private theorem box36647_14_gram993_run0_eq : (box36647_14_gram989_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_14_gram993_run0 := by decide +kernel

private theorem box36647_14_gram993_run : box36647_14_gram989_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_14_gram993_run0 :=
  box36647_14_gram993_run0_eq

private def box36647_14_gram993_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram993_run0 0 0 4 5 (114367572421611) false).map Grid.toRows)
private def box36647_14_gram993_left : Option (Grid 11) := box36647_14_gram993_leftRows.map Grid.ofRows
private theorem box36647_14_gram993_left_eq : splitChild? row36647Orientation.signs box36647_14_gram993_run0 0 0 4 5 (114367572421611) false = box36647_14_gram993_left := by decide +kernel

private def box36647_14_gram993_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram993_run0 0 0 4 5 (114367572421611) true).map Grid.toRows)
private def box36647_14_gram993_right : Option (Grid 11) := box36647_14_gram993_rightRows.map Grid.ofRows
private theorem box36647_14_gram993_right_eq : splitChild? row36647Orientation.signs box36647_14_gram993_run0 0 0 4 5 (114367572421611) true = box36647_14_gram993_right := by decide +kernel

private def box36647_14_gram994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram993_left.bind (run row36647Orientation.signs 8 0x61545462645261526542425121a66194915442a6a4659564))).map Grid.toRows)
private def box36647_14_gram994_run0 : Option (Grid 11) := box36647_14_gram994_run0Rows.map Grid.ofRows
private theorem box36647_14_gram994_run0_eq : (box36647_14_gram993_left.bind (run row36647Orientation.signs 8 0x61545462645261526542425121a66194915442a6a4659564)) = box36647_14_gram994_run0 := by decide +kernel

private def box36647_14_gram994_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram994_run0.bind (run row36647Orientation.signs 4 0x6154546264526152))).map Grid.toRows)
private def box36647_14_gram994_run8 : Option (Grid 11) := box36647_14_gram994_run8Rows.map Grid.ofRows
private theorem box36647_14_gram994_run8_eq : (box36647_14_gram994_run0.bind (run row36647Orientation.signs 4 0x6154546264526152)) = box36647_14_gram994_run8 := by decide +kernel

private theorem box36647_14_gram994_run : box36647_14_gram993_left.bind (run row36647Orientation.signs 12 0x61545462645261526542425121a66194915442a6a4659564) = box36647_14_gram994_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x61545462645261526542425121a66194915442a6a4659564 box36647_14_gram994_run0_eq (box36647_14_gram994_run8_eq)

def box36647_14_gram994 : Tree 11 := .close 12 0x61545462645261526542425121a66194915442a6a4659564
private theorem box36647_14_gram994_checked : box36647_14_gram994.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram993_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram994_run (by decide +kernel)

private def box36647_14_gram995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram993_right.bind (run row36647Orientation.signs 3 0x91549564a451))).map Grid.toRows)
private def box36647_14_gram995_run0 : Option (Grid 11) := box36647_14_gram995_run0Rows.map Grid.ofRows
private theorem box36647_14_gram995_run0_eq : (box36647_14_gram993_right.bind (run row36647Orientation.signs 3 0x91549564a451)) = box36647_14_gram995_run0 := by decide +kernel

private theorem box36647_14_gram995_run : box36647_14_gram993_right.bind (run row36647Orientation.signs 3 0x91549564a451) = box36647_14_gram995_run0 :=
  box36647_14_gram995_run0_eq

private def box36647_14_gram995_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram995_run0 0 0 4 6 (-163680793849423) false).map Grid.toRows)
private def box36647_14_gram995_left : Option (Grid 11) := box36647_14_gram995_leftRows.map Grid.ofRows
private theorem box36647_14_gram995_left_eq : splitChild? row36647Orientation.signs box36647_14_gram995_run0 0 0 4 6 (-163680793849423) false = box36647_14_gram995_left := by decide +kernel

private def box36647_14_gram995_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram995_run0 0 0 4 6 (-163680793849423) true).map Grid.toRows)
private def box36647_14_gram995_right : Option (Grid 11) := box36647_14_gram995_rightRows.map Grid.ofRows
private theorem box36647_14_gram995_right_eq : splitChild? row36647Orientation.signs box36647_14_gram995_run0 0 0 4 6 (-163680793849423) true = box36647_14_gram995_right := by decide +kernel

private def box36647_14_gram996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram995_left.bind (run row36647Orientation.signs 8 0x516461546152654242969276926492a42154a462a452425142a621a6a4656184a96481a9a496a96498648654))).map Grid.toRows)
private def box36647_14_gram996_run0 : Option (Grid 11) := box36647_14_gram996_run0Rows.map Grid.ofRows
private theorem box36647_14_gram996_run0_eq : (box36647_14_gram995_left.bind (run row36647Orientation.signs 8 0x516461546152654242969276926492a42154a462a452425142a621a6a4656184a96481a9a496a96498648654)) = box36647_14_gram996_run0 := by decide +kernel

private def box36647_14_gram996_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram996_run0.bind (run row36647Orientation.signs 8 0x516461546152654242969276926492a42154a462a452425142a621a6))).map Grid.toRows)
private def box36647_14_gram996_run8 : Option (Grid 11) := box36647_14_gram996_run8Rows.map Grid.ofRows
private theorem box36647_14_gram996_run8_eq : (box36647_14_gram996_run0.bind (run row36647Orientation.signs 8 0x516461546152654242969276926492a42154a462a452425142a621a6)) = box36647_14_gram996_run8 := by decide +kernel

private def box36647_14_gram996_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram996_run8.bind (run row36647Orientation.signs 6 0x516461546152654242969276))).map Grid.toRows)
private def box36647_14_gram996_run16 : Option (Grid 11) := box36647_14_gram996_run16Rows.map Grid.ofRows
private theorem box36647_14_gram996_run16_eq : (box36647_14_gram996_run8.bind (run row36647Orientation.signs 6 0x516461546152654242969276)) = box36647_14_gram996_run16 := by decide +kernel

private theorem box36647_14_gram996_run : box36647_14_gram995_left.bind (run row36647Orientation.signs 22 0x516461546152654242969276926492a42154a462a452425142a621a6a4656184a96481a9a496a96498648654) = box36647_14_gram996_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x516461546152654242969276926492a42154a462a452425142a621a6a4656184a96481a9a496a96498648654 box36647_14_gram996_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x516461546152654242969276926492a42154a462a452425142a621a6 box36647_14_gram996_run8_eq (box36647_14_gram996_run16_eq))

def box36647_14_gram996 : Tree 11 := .close 22 0x516461546152654242969276926492a42154a462a452425142a621a6a4656184a96481a9a496a96498648654
private theorem box36647_14_gram996_checked : box36647_14_gram996.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram995_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram996_run (by decide +kernel)

private def box36647_14_gram997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram995_right.bind (run row36647Orientation.signs 8 0x52646542425121a942a69276a465a964))).map Grid.toRows)
private def box36647_14_gram997_run0 : Option (Grid 11) := box36647_14_gram997_run0Rows.map Grid.ofRows
private theorem box36647_14_gram997_run0_eq : (box36647_14_gram995_right.bind (run row36647Orientation.signs 8 0x52646542425121a942a69276a465a964)) = box36647_14_gram997_run0 := by decide +kernel

private theorem box36647_14_gram997_run : box36647_14_gram995_right.bind (run row36647Orientation.signs 8 0x52646542425121a942a69276a465a964) = box36647_14_gram997_run0 :=
  box36647_14_gram997_run0_eq

def box36647_14_gram997 : Tree 11 := .close 8 0x52646542425121a942a69276a465a964
private theorem box36647_14_gram997_checked : box36647_14_gram997.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram995_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram997_run (by decide +kernel)

def box36647_14_gram995 : Tree 11 := .split 3 0x91549564a451 4 6 (-163680793849423) box36647_14_gram996 box36647_14_gram997
private theorem box36647_14_gram995_checked : box36647_14_gram995.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram993_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram995_run box36647_14_gram995_left_eq box36647_14_gram995_right_eq box36647_14_gram996_checked box36647_14_gram997_checked

def box36647_14_gram993 : Tree 11 := .split 1 0xa265 4 5 (114367572421611) box36647_14_gram994 box36647_14_gram995
private theorem box36647_14_gram993_checked : box36647_14_gram993.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram989_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram993_run box36647_14_gram993_left_eq box36647_14_gram993_right_eq box36647_14_gram994_checked box36647_14_gram995_checked

def box36647_14_gram989 : Tree 11 := .split 0 0x0 5 6 (77382656350752) box36647_14_gram990 box36647_14_gram993
theorem box36647_14_gram989_checked : box36647_14_gram989.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram943_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram989_run box36647_14_gram989_left_eq box36647_14_gram989_right_eq box36647_14_gram990_checked box36647_14_gram993_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
