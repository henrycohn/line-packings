module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

/-! # Gram checks for row 27686 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_8_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram111_left.bind (run row27686Orientation.signs 3 0xa974a4719741))).map Grid.toRows)
private def box27686_8_gram112_run0 : Option (Grid 12) := box27686_8_gram112_run0Rows.map Grid.ofRows
private theorem box27686_8_gram112_run0_eq : (box27686_8_gram111_left.bind (run row27686Orientation.signs 3 0xa974a4719741)) = box27686_8_gram112_run0 := by decide +kernel

private theorem box27686_8_gram112_run : box27686_8_gram111_left.bind (run row27686Orientation.signs 3 0xa974a4719741) = box27686_8_gram112_run0 :=
  box27686_8_gram112_run0_eq

private def box27686_8_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram112_run0 0 0 3 7 (-11435552781389) false).map Grid.toRows)
private def box27686_8_gram112_left : Option (Grid 12) := box27686_8_gram112_leftRows.map Grid.ofRows
private theorem box27686_8_gram112_left_eq : splitChild? row27686Orientation.signs box27686_8_gram112_run0 0 0 3 7 (-11435552781389) false = box27686_8_gram112_left := by decide +kernel

private def box27686_8_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram112_run0 0 0 3 7 (-11435552781389) true).map Grid.toRows)
private def box27686_8_gram112_right : Option (Grid 12) := box27686_8_gram112_rightRows.map Grid.ofRows
private theorem box27686_8_gram112_right_eq : splitChild? row27686Orientation.signs box27686_8_gram112_run0 0 0 3 7 (-11435552781389) true = box27686_8_gram112_right := by decide +kernel

private def box27686_8_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram112_left.bind (run row27686Orientation.signs 4 0x4370974071307031))).map Grid.toRows)
private def box27686_8_gram113_run0 : Option (Grid 12) := box27686_8_gram113_run0Rows.map Grid.ofRows
private theorem box27686_8_gram113_run0_eq : (box27686_8_gram112_left.bind (run row27686Orientation.signs 4 0x4370974071307031)) = box27686_8_gram113_run0 := by decide +kernel

private theorem box27686_8_gram113_run : box27686_8_gram112_left.bind (run row27686Orientation.signs 4 0x4370974071307031) = box27686_8_gram113_run0 :=
  box27686_8_gram113_run0_eq

private def box27686_8_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram113_run0 0 0 1 10 (135120817922785) false).map Grid.toRows)
private def box27686_8_gram113_left : Option (Grid 12) := box27686_8_gram113_leftRows.map Grid.ofRows
private theorem box27686_8_gram113_left_eq : splitChild? row27686Orientation.signs box27686_8_gram113_run0 0 0 1 10 (135120817922785) false = box27686_8_gram113_left := by decide +kernel

private def box27686_8_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram113_run0 0 0 1 10 (135120817922785) true).map Grid.toRows)
private def box27686_8_gram113_right : Option (Grid 12) := box27686_8_gram113_rightRows.map Grid.ofRows
private theorem box27686_8_gram113_right_eq : splitChild? row27686Orientation.signs box27686_8_gram113_run0 0 0 1 10 (135120817922785) true = box27686_8_gram113_right := by decide +kernel

private def box27686_8_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram113_left.bind (run row27686Orientation.signs 6 0xa051a041504154a1a471a341))).map Grid.toRows)
private def box27686_8_gram114_run0 : Option (Grid 12) := box27686_8_gram114_run0Rows.map Grid.ofRows
private theorem box27686_8_gram114_run0_eq : (box27686_8_gram113_left.bind (run row27686Orientation.signs 6 0xa051a041504154a1a471a341)) = box27686_8_gram114_run0 := by decide +kernel

private theorem box27686_8_gram114_run : box27686_8_gram113_left.bind (run row27686Orientation.signs 6 0xa051a041504154a1a471a341) = box27686_8_gram114_run0 :=
  box27686_8_gram114_run0_eq

private def box27686_8_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram114_run0 0 0 1 7 (-177057039429072) false).map Grid.toRows)
private def box27686_8_gram114_left : Option (Grid 12) := box27686_8_gram114_leftRows.map Grid.ofRows
private theorem box27686_8_gram114_left_eq : splitChild? row27686Orientation.signs box27686_8_gram114_run0 0 0 1 7 (-177057039429072) false = box27686_8_gram114_left := by decide +kernel

private def box27686_8_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram114_run0 0 0 1 7 (-177057039429072) true).map Grid.toRows)
private def box27686_8_gram114_right : Option (Grid 12) := box27686_8_gram114_rightRows.map Grid.ofRows
private theorem box27686_8_gram114_right_eq : splitChild? row27686Orientation.signs box27686_8_gram114_run0 0 0 1 7 (-177057039429072) true = box27686_8_gram114_right := by decide +kernel

private def box27686_8_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram114_left.bind (run row27686Orientation.signs 1 0x3071))).map Grid.toRows)
private def box27686_8_gram115_run0 : Option (Grid 12) := box27686_8_gram115_run0Rows.map Grid.ofRows
private theorem box27686_8_gram115_run0_eq : (box27686_8_gram114_left.bind (run row27686Orientation.signs 1 0x3071)) = box27686_8_gram115_run0 := by decide +kernel

private theorem box27686_8_gram115_run : box27686_8_gram114_left.bind (run row27686Orientation.signs 1 0x3071) = box27686_8_gram115_run0 :=
  box27686_8_gram115_run0_eq

def box27686_8_gram115 : Tree 12 := .close 1 0x3071
private theorem box27686_8_gram115_checked : box27686_8_gram115.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram114_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram115_run (by decide +kernel)

private def box27686_8_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram114_right.bind (run row27686Orientation.signs 18 0xa983a341a490987087a380a3a983a341a0419870a94087a380a39073a471a37143717031))).map Grid.toRows)
private def box27686_8_gram116_run0 : Option (Grid 12) := box27686_8_gram116_run0Rows.map Grid.ofRows
private theorem box27686_8_gram116_run0_eq : (box27686_8_gram114_right.bind (run row27686Orientation.signs 18 0xa983a341a490987087a380a3a983a341a0419870a94087a380a39073a471a37143717031)) = box27686_8_gram116_run0 := by decide +kernel

private theorem box27686_8_gram116_run : box27686_8_gram114_right.bind (run row27686Orientation.signs 18 0xa983a341a490987087a380a3a983a341a0419870a94087a380a39073a471a37143717031) = box27686_8_gram116_run0 :=
  box27686_8_gram116_run0_eq

def box27686_8_gram116 : Tree 12 := .close 18 0xa983a341a490987087a380a3a983a341a0419870a94087a380a39073a471a37143717031
private theorem box27686_8_gram116_checked : box27686_8_gram116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram114_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram116_run (by decide +kernel)

def box27686_8_gram114 : Tree 12 := .split 6 0xa051a041504154a1a471a341 1 7 (-177057039429072) box27686_8_gram115 box27686_8_gram116
private theorem box27686_8_gram114_checked : box27686_8_gram114.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram113_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram114_run box27686_8_gram114_left_eq box27686_8_gram114_right_eq box27686_8_gram115_checked box27686_8_gram116_checked

private def box27686_8_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram113_right.bind (run row27686Orientation.signs 9 0x87a380a3a051a341a041507375a1a471a451))).map Grid.toRows)
private def box27686_8_gram117_run0 : Option (Grid 12) := box27686_8_gram117_run0Rows.map Grid.ofRows
private theorem box27686_8_gram117_run0_eq : (box27686_8_gram113_right.bind (run row27686Orientation.signs 9 0x87a380a3a051a341a041507375a1a471a451)) = box27686_8_gram117_run0 := by decide +kernel

private theorem box27686_8_gram117_run : box27686_8_gram113_right.bind (run row27686Orientation.signs 9 0x87a380a3a051a341a041507375a1a471a451) = box27686_8_gram117_run0 :=
  box27686_8_gram117_run0_eq

private def box27686_8_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram117_run0 0 0 1 7 (-177057039429072) false).map Grid.toRows)
private def box27686_8_gram117_left : Option (Grid 12) := box27686_8_gram117_leftRows.map Grid.ofRows
private theorem box27686_8_gram117_left_eq : splitChild? row27686Orientation.signs box27686_8_gram117_run0 0 0 1 7 (-177057039429072) false = box27686_8_gram117_left := by decide +kernel

private def box27686_8_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram117_run0 0 0 1 7 (-177057039429072) true).map Grid.toRows)
private def box27686_8_gram117_right : Option (Grid 12) := box27686_8_gram117_rightRows.map Grid.ofRows
private theorem box27686_8_gram117_right_eq : splitChild? row27686Orientation.signs box27686_8_gram117_run0 0 0 1 7 (-177057039429072) true = box27686_8_gram117_right := by decide +kernel

private def box27686_8_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram117_left.bind (run row27686Orientation.signs 1 0x3071))).map Grid.toRows)
private def box27686_8_gram118_run0 : Option (Grid 12) := box27686_8_gram118_run0Rows.map Grid.ofRows
private theorem box27686_8_gram118_run0_eq : (box27686_8_gram117_left.bind (run row27686Orientation.signs 1 0x3071)) = box27686_8_gram118_run0 := by decide +kernel

private theorem box27686_8_gram118_run : box27686_8_gram117_left.bind (run row27686Orientation.signs 1 0x3071) = box27686_8_gram118_run0 :=
  box27686_8_gram118_run0_eq

def box27686_8_gram118 : Tree 12 := .close 1 0x3071
private theorem box27686_8_gram118_checked : box27686_8_gram118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram117_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram118_run (by decide +kernel)

private def box27686_8_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram117_right.bind (run row27686Orientation.signs 11 0x73a8a37073a88793703173a887939870974090737031))).map Grid.toRows)
private def box27686_8_gram119_run0 : Option (Grid 12) := box27686_8_gram119_run0Rows.map Grid.ofRows
private theorem box27686_8_gram119_run0_eq : (box27686_8_gram117_right.bind (run row27686Orientation.signs 11 0x73a8a37073a88793703173a887939870974090737031)) = box27686_8_gram119_run0 := by decide +kernel

private theorem box27686_8_gram119_run : box27686_8_gram117_right.bind (run row27686Orientation.signs 11 0x73a8a37073a88793703173a887939870974090737031) = box27686_8_gram119_run0 :=
  box27686_8_gram119_run0_eq

def box27686_8_gram119 : Tree 12 := .close 11 0x73a8a37073a88793703173a887939870974090737031
private theorem box27686_8_gram119_checked : box27686_8_gram119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram117_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram119_run (by decide +kernel)

def box27686_8_gram117 : Tree 12 := .split 9 0x87a380a3a051a341a041507375a1a471a451 1 7 (-177057039429072) box27686_8_gram118 box27686_8_gram119
private theorem box27686_8_gram117_checked : box27686_8_gram117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram113_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram117_run box27686_8_gram117_left_eq box27686_8_gram117_right_eq box27686_8_gram118_checked box27686_8_gram119_checked

def box27686_8_gram113 : Tree 12 := .split 4 0x4370974071307031 1 10 (135120817922785) box27686_8_gram114 box27686_8_gram117
private theorem box27686_8_gram113_checked : box27686_8_gram113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram112_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram113_run box27686_8_gram113_left_eq box27686_8_gram113_right_eq box27686_8_gram114_checked box27686_8_gram117_checked

private def box27686_8_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram112_right.bind (run row27686Orientation.signs 31 0x8093a2739073507375a17031a3219740713021303210a27390737031a3219740713021303210a2737031a321213032107130213032102173327175317031))).map Grid.toRows)
private def box27686_8_gram120_run0 : Option (Grid 12) := box27686_8_gram120_run0Rows.map Grid.ofRows
private theorem box27686_8_gram120_run0_eq : (box27686_8_gram112_right.bind (run row27686Orientation.signs 31 0x8093a2739073507375a17031a3219740713021303210a27390737031a3219740713021303210a2737031a321213032107130213032102173327175317031)) = box27686_8_gram120_run0 := by decide +kernel

private theorem box27686_8_gram120_run : box27686_8_gram112_right.bind (run row27686Orientation.signs 31 0x8093a2739073507375a17031a3219740713021303210a27390737031a3219740713021303210a2737031a321213032107130213032102173327175317031) = box27686_8_gram120_run0 :=
  box27686_8_gram120_run0_eq

private def box27686_8_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram120_run0 0 0 1 10 (135120817922785) false).map Grid.toRows)
private def box27686_8_gram120_left : Option (Grid 12) := box27686_8_gram120_leftRows.map Grid.ofRows
private theorem box27686_8_gram120_left_eq : splitChild? row27686Orientation.signs box27686_8_gram120_run0 0 0 1 10 (135120817922785) false = box27686_8_gram120_left := by decide +kernel

private def box27686_8_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram120_run0 0 0 1 10 (135120817922785) true).map Grid.toRows)
private def box27686_8_gram120_right : Option (Grid 12) := box27686_8_gram120_rightRows.map Grid.ofRows
private theorem box27686_8_gram120_right_eq : splitChild? row27686Orientation.signs box27686_8_gram120_run0 0 0 1 10 (135120817922785) true = box27686_8_gram120_right := by decide +kernel

private def box27686_8_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram120_left.bind (run row27686Orientation.signs 13 0xa097a094a983a9709870a37087a380a3a073a471a051a341a321))).map Grid.toRows)
private def box27686_8_gram121_run0 : Option (Grid 12) := box27686_8_gram121_run0Rows.map Grid.ofRows
private theorem box27686_8_gram121_run0_eq : (box27686_8_gram120_left.bind (run row27686Orientation.signs 13 0xa097a094a983a9709870a37087a380a3a073a471a051a341a321)) = box27686_8_gram121_run0 := by decide +kernel

private theorem box27686_8_gram121_run : box27686_8_gram120_left.bind (run row27686Orientation.signs 13 0xa097a094a983a9709870a37087a380a3a073a471a051a341a321) = box27686_8_gram121_run0 :=
  box27686_8_gram121_run0_eq

def box27686_8_gram121 : Tree 12 := .close 13 0xa097a094a983a9709870a37087a380a3a073a471a051a341a321
private theorem box27686_8_gram121_checked : box27686_8_gram121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram120_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram121_run (by decide +kernel)

private def box27686_8_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram120_right.bind (run row27686Orientation.signs 9 0xa983a9709870a37587a380a375a1a351a051))).map Grid.toRows)
private def box27686_8_gram122_run0 : Option (Grid 12) := box27686_8_gram122_run0Rows.map Grid.ofRows
private theorem box27686_8_gram122_run0_eq : (box27686_8_gram120_right.bind (run row27686Orientation.signs 9 0xa983a9709870a37587a380a375a1a351a051)) = box27686_8_gram122_run0 := by decide +kernel

private theorem box27686_8_gram122_run : box27686_8_gram120_right.bind (run row27686Orientation.signs 9 0xa983a9709870a37587a380a375a1a351a051) = box27686_8_gram122_run0 :=
  box27686_8_gram122_run0_eq

def box27686_8_gram122 : Tree 12 := .close 9 0xa983a9709870a37587a380a375a1a351a051
private theorem box27686_8_gram122_checked : box27686_8_gram122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram120_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram122_run (by decide +kernel)

def box27686_8_gram120 : Tree 12 := .split 31 0x8093a2739073507375a17031a3219740713021303210a27390737031a3219740713021303210a2737031a321213032107130213032102173327175317031 1 10 (135120817922785) box27686_8_gram121 box27686_8_gram122
private theorem box27686_8_gram120_checked : box27686_8_gram120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram112_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram120_run box27686_8_gram120_left_eq box27686_8_gram120_right_eq box27686_8_gram121_checked box27686_8_gram122_checked

def box27686_8_gram112 : Tree 12 := .split 3 0xa974a4719741 3 7 (-11435552781389) box27686_8_gram113 box27686_8_gram120
theorem box27686_8_gram112_checked : box27686_8_gram112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram111_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram112_run box27686_8_gram112_left_eq box27686_8_gram112_right_eq box27686_8_gram113_checked box27686_8_gram120_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
