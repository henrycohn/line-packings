module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram1581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1580_left.bind (run row27686Orientation.signs 6 0xa940a051a341507375a1a471))).map Grid.toRows)
private def box27686_25_gram1581_run0 : Option (Grid 12) := box27686_25_gram1581_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1581_run0_eq : (box27686_25_gram1580_left.bind (run row27686Orientation.signs 6 0xa940a051a341507375a1a471)) = box27686_25_gram1581_run0 := by decide +kernel

private theorem box27686_25_gram1581_run : box27686_25_gram1580_left.bind (run row27686Orientation.signs 6 0xa940a051a341507375a1a471) = box27686_25_gram1581_run0 :=
  box27686_25_gram1581_run0_eq

private def box27686_25_gram1581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1581_run0 0 0 3 7 (31491043460220) false).map Grid.toRows)
private def box27686_25_gram1581_left : Option (Grid 12) := box27686_25_gram1581_leftRows.map Grid.ofRows
private theorem box27686_25_gram1581_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1581_run0 0 0 3 7 (31491043460220) false = box27686_25_gram1581_left := by decide +kernel

private def box27686_25_gram1581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1581_run0 0 0 3 7 (31491043460220) true).map Grid.toRows)
private def box27686_25_gram1581_right : Option (Grid 12) := box27686_25_gram1581_rightRows.map Grid.ofRows
private theorem box27686_25_gram1581_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1581_run0 0 0 3 7 (31491043460220) true = box27686_25_gram1581_right := by decide +kernel

private def box27686_25_gram1582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1581_left.bind (run row27686Orientation.signs 3 0x974140319173))).map Grid.toRows)
private def box27686_25_gram1582_run0 : Option (Grid 12) := box27686_25_gram1582_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1582_run0_eq : (box27686_25_gram1581_left.bind (run row27686Orientation.signs 3 0x974140319173)) = box27686_25_gram1582_run0 := by decide +kernel

private theorem box27686_25_gram1582_run : box27686_25_gram1581_left.bind (run row27686Orientation.signs 3 0x974140319173) = box27686_25_gram1582_run0 :=
  box27686_25_gram1582_run0_eq

private def box27686_25_gram1582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1582_run0 0 0 1 7 (-106521794291262) false).map Grid.toRows)
private def box27686_25_gram1582_left : Option (Grid 12) := box27686_25_gram1582_leftRows.map Grid.ofRows
private theorem box27686_25_gram1582_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1582_run0 0 0 1 7 (-106521794291262) false = box27686_25_gram1582_left := by decide +kernel

private def box27686_25_gram1582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1582_run0 0 0 1 7 (-106521794291262) true).map Grid.toRows)
private def box27686_25_gram1582_right : Option (Grid 12) := box27686_25_gram1582_rightRows.map Grid.ofRows
private theorem box27686_25_gram1582_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1582_run0 0 0 1 7 (-106521794291262) true = box27686_25_gram1582_right := by decide +kernel

private def box27686_25_gram1583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1582_left.bind (run row27686Orientation.signs 32 0x93a8a38787a38793a9839873a940974073a8a387a08487a3879384939873907380738471a341a4909740981084a787a380a38793a983a07390739871a3414031974087a39143a471a37143717031))).map Grid.toRows)
private def box27686_25_gram1583_run0 : Option (Grid 12) := box27686_25_gram1583_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1583_run0_eq : (box27686_25_gram1582_left.bind (run row27686Orientation.signs 32 0x93a8a38787a38793a9839873a940974073a8a387a08487a3879384939873907380738471a341a4909740981084a787a380a38793a983a07390739871a3414031974087a39143a471a37143717031)) = box27686_25_gram1583_run0 := by decide +kernel

private def box27686_25_gram1583_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1583_run0.bind (run row27686Orientation.signs 7 0x93a8a38787a38793a9839873a940))).map Grid.toRows)
private def box27686_25_gram1583_run32 : Option (Grid 12) := box27686_25_gram1583_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1583_run32_eq : (box27686_25_gram1583_run0.bind (run row27686Orientation.signs 7 0x93a8a38787a38793a9839873a940)) = box27686_25_gram1583_run32 := by decide +kernel

private theorem box27686_25_gram1583_run : box27686_25_gram1582_left.bind (run row27686Orientation.signs 39 0x93a8a38787a38793a9839873a940974073a8a387a08487a3879384939873907380738471a341a4909740981084a787a380a38793a983a07390739871a3414031974087a39143a471a37143717031) = box27686_25_gram1583_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x93a8a38787a38793a9839873a940974073a8a387a08487a3879384939873907380738471a341a4909740981084a787a380a38793a983a07390739871a3414031974087a39143a471a37143717031 box27686_25_gram1583_run0_eq (box27686_25_gram1583_run32_eq)

def box27686_25_gram1583 : Tree 12 := .close 39 0x93a8a38787a38793a9839873a940974073a8a387a08487a3879384939873907380738471a341a4909740981084a787a380a38793a983a07390739871a3414031974087a39143a471a37143717031
private theorem box27686_25_gram1583_checked : box27686_25_gram1583.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1582_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1583_run (by decide +kernel)

private def box27686_25_gram1584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1582_right.bind (run row27686Orientation.signs 15 0x984084a787938493807398719740914087a340319143a471a37143717031))).map Grid.toRows)
private def box27686_25_gram1584_run0 : Option (Grid 12) := box27686_25_gram1584_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1584_run0_eq : (box27686_25_gram1582_right.bind (run row27686Orientation.signs 15 0x984084a787938493807398719740914087a340319143a471a37143717031)) = box27686_25_gram1584_run0 := by decide +kernel

private theorem box27686_25_gram1584_run : box27686_25_gram1582_right.bind (run row27686Orientation.signs 15 0x984084a787938493807398719740914087a340319143a471a37143717031) = box27686_25_gram1584_run0 :=
  box27686_25_gram1584_run0_eq

private def box27686_25_gram1584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1584_run0 0 0 1 10 (129203739988456) false).map Grid.toRows)
private def box27686_25_gram1584_left : Option (Grid 12) := box27686_25_gram1584_leftRows.map Grid.ofRows
private theorem box27686_25_gram1584_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1584_run0 0 0 1 10 (129203739988456) false = box27686_25_gram1584_left := by decide +kernel

private def box27686_25_gram1584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1584_run0 0 0 1 10 (129203739988456) true).map Grid.toRows)
private def box27686_25_gram1584_right : Option (Grid 12) := box27686_25_gram1584_rightRows.map Grid.ofRows
private theorem box27686_25_gram1584_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1584_run0 0 0 1 10 (129203739988456) true = box27686_25_gram1584_right := by decide +kernel

private def box27686_25_gram1585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1584_left.bind (run row27686Orientation.signs 6 0xa094a983a073a471a051a341))).map Grid.toRows)
private def box27686_25_gram1585_run0 : Option (Grid 12) := box27686_25_gram1585_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1585_run0_eq : (box27686_25_gram1584_left.bind (run row27686Orientation.signs 6 0xa094a983a073a471a051a341)) = box27686_25_gram1585_run0 := by decide +kernel

private theorem box27686_25_gram1585_run : box27686_25_gram1584_left.bind (run row27686Orientation.signs 6 0xa094a983a073a471a051a341) = box27686_25_gram1585_run0 :=
  box27686_25_gram1585_run0_eq

def box27686_25_gram1585 : Tree 12 := .close 6 0xa094a983a073a471a051a341
private theorem box27686_25_gram1585_checked : box27686_25_gram1585.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1584_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1585_run (by decide +kernel)

private def box27686_25_gram1586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1584_right.bind (run row27686Orientation.signs 16 0x93a898a3a341a490a94090a3a9839873a073a341a94087a3a073a471a051a341))).map Grid.toRows)
private def box27686_25_gram1586_run0 : Option (Grid 12) := box27686_25_gram1586_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1586_run0_eq : (box27686_25_gram1584_right.bind (run row27686Orientation.signs 16 0x93a898a3a341a490a94090a3a9839873a073a341a94087a3a073a471a051a341)) = box27686_25_gram1586_run0 := by decide +kernel

private theorem box27686_25_gram1586_run : box27686_25_gram1584_right.bind (run row27686Orientation.signs 16 0x93a898a3a341a490a94090a3a9839873a073a341a94087a3a073a471a051a341) = box27686_25_gram1586_run0 :=
  box27686_25_gram1586_run0_eq

def box27686_25_gram1586 : Tree 12 := .close 16 0x93a898a3a341a490a94090a3a9839873a073a341a94087a3a073a471a051a341
private theorem box27686_25_gram1586_checked : box27686_25_gram1586.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1584_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1586_run (by decide +kernel)

def box27686_25_gram1584 : Tree 12 := .split 15 0x984084a787938493807398719740914087a340319143a471a37143717031 1 10 (129203739988456) box27686_25_gram1585 box27686_25_gram1586
private theorem box27686_25_gram1584_checked : box27686_25_gram1584.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1582_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1584_run box27686_25_gram1584_left_eq box27686_25_gram1584_right_eq box27686_25_gram1585_checked box27686_25_gram1586_checked

def box27686_25_gram1582 : Tree 12 := .split 3 0x974140319173 1 7 (-106521794291262) box27686_25_gram1583 box27686_25_gram1584
private theorem box27686_25_gram1582_checked : box27686_25_gram1582.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1581_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1582_run box27686_25_gram1582_left_eq box27686_25_gram1582_right_eq box27686_25_gram1583_checked box27686_25_gram1584_checked

private def box27686_25_gram1587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1581_right.bind (run row27686Orientation.signs 3 0x403197a34371))).map Grid.toRows)
private def box27686_25_gram1587_run0 : Option (Grid 12) := box27686_25_gram1587_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1587_run0_eq : (box27686_25_gram1581_right.bind (run row27686Orientation.signs 3 0x403197a34371)) = box27686_25_gram1587_run0 := by decide +kernel

private theorem box27686_25_gram1587_run : box27686_25_gram1581_right.bind (run row27686Orientation.signs 3 0x403197a34371) = box27686_25_gram1587_run0 :=
  box27686_25_gram1587_run0_eq

private def box27686_25_gram1587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1587_run0 0 0 1 7 (-106521794291262) false).map Grid.toRows)
private def box27686_25_gram1587_left : Option (Grid 12) := box27686_25_gram1587_leftRows.map Grid.ofRows
private theorem box27686_25_gram1587_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1587_run0 0 0 1 7 (-106521794291262) false = box27686_25_gram1587_left := by decide +kernel

private def box27686_25_gram1587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1587_run0 0 0 1 7 (-106521794291262) true).map Grid.toRows)
private def box27686_25_gram1587_right : Option (Grid 12) := box27686_25_gram1587_rightRows.map Grid.ofRows
private theorem box27686_25_gram1587_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1587_run0 0 0 1 7 (-106521794291262) true = box27686_25_gram1587_right := by decide +kernel

private def box27686_25_gram1588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1587_left.bind (run row27686Orientation.signs 27 0xa094a493a9839073a341a490a94097409810917497a380a3a983a07390739871a3414031a940974087a391739143a471a37143717031))).map Grid.toRows)
private def box27686_25_gram1588_run0 : Option (Grid 12) := box27686_25_gram1588_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1588_run0_eq : (box27686_25_gram1587_left.bind (run row27686Orientation.signs 27 0xa094a493a9839073a341a490a94097409810917497a380a3a983a07390739871a3414031a940974087a391739143a471a37143717031)) = box27686_25_gram1588_run0 := by decide +kernel

private theorem box27686_25_gram1588_run : box27686_25_gram1587_left.bind (run row27686Orientation.signs 27 0xa094a493a9839073a341a490a94097409810917497a380a3a983a07390739871a3414031a940974087a391739143a471a37143717031) = box27686_25_gram1588_run0 :=
  box27686_25_gram1588_run0_eq

def box27686_25_gram1588 : Tree 12 := .close 27 0xa094a493a9839073a341a490a94097409810917497a380a3a983a07390739871a3414031a940974087a391739143a471a37143717031
private theorem box27686_25_gram1588_checked : box27686_25_gram1588.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1587_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1588_run (by decide +kernel)

private def box27686_25_gram1589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1587_right.bind (run row27686Orientation.signs 18 0xa9409873907397839840974084a787a380a38493a0739073a34140319740a47143717031))).map Grid.toRows)
private def box27686_25_gram1589_run0 : Option (Grid 12) := box27686_25_gram1589_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1589_run0_eq : (box27686_25_gram1587_right.bind (run row27686Orientation.signs 18 0xa9409873907397839840974084a787a380a38493a0739073a34140319740a47143717031)) = box27686_25_gram1589_run0 := by decide +kernel

private theorem box27686_25_gram1589_run : box27686_25_gram1587_right.bind (run row27686Orientation.signs 18 0xa9409873907397839840974084a787a380a38493a0739073a34140319740a47143717031) = box27686_25_gram1589_run0 :=
  box27686_25_gram1589_run0_eq

private def box27686_25_gram1589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1589_run0 0 0 1 10 (129203739988456) false).map Grid.toRows)
private def box27686_25_gram1589_left : Option (Grid 12) := box27686_25_gram1589_leftRows.map Grid.ofRows
private theorem box27686_25_gram1589_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1589_run0 0 0 1 10 (129203739988456) false = box27686_25_gram1589_left := by decide +kernel

private def box27686_25_gram1589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1589_run0 0 0 1 10 (129203739988456) true).map Grid.toRows)
private def box27686_25_gram1589_right : Option (Grid 12) := box27686_25_gram1589_rightRows.map Grid.ofRows
private theorem box27686_25_gram1589_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1589_run0 0 0 1 10 (129203739988456) true = box27686_25_gram1589_right := by decide +kernel

private def box27686_25_gram1590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1589_left.bind (run row27686Orientation.signs 5 0xa094a493a983a051a341))).map Grid.toRows)
private def box27686_25_gram1590_run0 : Option (Grid 12) := box27686_25_gram1590_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1590_run0_eq : (box27686_25_gram1589_left.bind (run row27686Orientation.signs 5 0xa094a493a983a051a341)) = box27686_25_gram1590_run0 := by decide +kernel

private theorem box27686_25_gram1590_run : box27686_25_gram1589_left.bind (run row27686Orientation.signs 5 0xa094a493a983a051a341) = box27686_25_gram1590_run0 :=
  box27686_25_gram1590_run0_eq

def box27686_25_gram1590 : Tree 12 := .close 5 0xa094a493a983a051a341
private theorem box27686_25_gram1590_checked : box27686_25_gram1590.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1589_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1590_run (by decide +kernel)

private def box27686_25_gram1591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1589_right.bind (run row27686Orientation.signs 4 0x93a898a3a983a341))).map Grid.toRows)
private def box27686_25_gram1591_run0 : Option (Grid 12) := box27686_25_gram1591_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1591_run0_eq : (box27686_25_gram1589_right.bind (run row27686Orientation.signs 4 0x93a898a3a983a341)) = box27686_25_gram1591_run0 := by decide +kernel

private theorem box27686_25_gram1591_run : box27686_25_gram1589_right.bind (run row27686Orientation.signs 4 0x93a898a3a983a341) = box27686_25_gram1591_run0 :=
  box27686_25_gram1591_run0_eq

def box27686_25_gram1591 : Tree 12 := .close 4 0x93a898a3a983a341
private theorem box27686_25_gram1591_checked : box27686_25_gram1591.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1589_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1591_run (by decide +kernel)

def box27686_25_gram1589 : Tree 12 := .split 18 0xa9409873907397839840974084a787a380a38493a0739073a34140319740a47143717031 1 10 (129203739988456) box27686_25_gram1590 box27686_25_gram1591
private theorem box27686_25_gram1589_checked : box27686_25_gram1589.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1587_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1589_run box27686_25_gram1589_left_eq box27686_25_gram1589_right_eq box27686_25_gram1590_checked box27686_25_gram1591_checked

def box27686_25_gram1587 : Tree 12 := .split 3 0x403197a34371 1 7 (-106521794291262) box27686_25_gram1588 box27686_25_gram1589
private theorem box27686_25_gram1587_checked : box27686_25_gram1587.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1581_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1587_run box27686_25_gram1587_left_eq box27686_25_gram1587_right_eq box27686_25_gram1588_checked box27686_25_gram1589_checked

def box27686_25_gram1581 : Tree 12 := .split 6 0xa940a051a341507375a1a471 3 7 (31491043460220) box27686_25_gram1582 box27686_25_gram1587
theorem box27686_25_gram1581_checked : box27686_25_gram1581.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1580_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1581_run box27686_25_gram1581_left_eq box27686_25_gram1581_right_eq box27686_25_gram1582_checked box27686_25_gram1587_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
