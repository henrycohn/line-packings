module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram184_left.bind (run row27686Orientation.signs 4 0x437575a154a1a941))).map Grid.toRows)
private def box27686_31_gram185_run0 : Option (Grid 12) := box27686_31_gram185_run0Rows.map Grid.ofRows
private theorem box27686_31_gram185_run0_eq : (box27686_31_gram184_left.bind (run row27686Orientation.signs 4 0x437575a154a1a941)) = box27686_31_gram185_run0 := by decide +kernel

private theorem box27686_31_gram185_run : box27686_31_gram184_left.bind (run row27686Orientation.signs 4 0x437575a154a1a941) = box27686_31_gram185_run0 :=
  box27686_31_gram185_run0_eq

private def box27686_31_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram185_run0 0 0 1 7 (-139492846566683) false).map Grid.toRows)
private def box27686_31_gram185_left : Option (Grid 12) := box27686_31_gram185_leftRows.map Grid.ofRows
private theorem box27686_31_gram185_left_eq : splitChild? row27686Orientation.signs box27686_31_gram185_run0 0 0 1 7 (-139492846566683) false = box27686_31_gram185_left := by decide +kernel

private def box27686_31_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram185_run0 0 0 1 7 (-139492846566683) true).map Grid.toRows)
private def box27686_31_gram185_right : Option (Grid 12) := box27686_31_gram185_rightRows.map Grid.ofRows
private theorem box27686_31_gram185_right_eq : splitChild? row27686Orientation.signs box27686_31_gram185_run0 0 0 1 7 (-139492846566683) true = box27686_31_gram185_right := by decide +kernel

private def box27686_31_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram185_left.bind (run row27686Orientation.signs 2 0xa4719741))).map Grid.toRows)
private def box27686_31_gram186_run0 : Option (Grid 12) := box27686_31_gram186_run0Rows.map Grid.ofRows
private theorem box27686_31_gram186_run0_eq : (box27686_31_gram185_left.bind (run row27686Orientation.signs 2 0xa4719741)) = box27686_31_gram186_run0 := by decide +kernel

private theorem box27686_31_gram186_run : box27686_31_gram185_left.bind (run row27686Orientation.signs 2 0xa4719741) = box27686_31_gram186_run0 :=
  box27686_31_gram186_run0_eq

private def box27686_31_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram186_run0 0 0 3 7 (-12912544200996) false).map Grid.toRows)
private def box27686_31_gram186_left : Option (Grid 12) := box27686_31_gram186_leftRows.map Grid.ofRows
private theorem box27686_31_gram186_left_eq : splitChild? row27686Orientation.signs box27686_31_gram186_run0 0 0 3 7 (-12912544200996) false = box27686_31_gram186_left := by decide +kernel

private def box27686_31_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram186_run0 0 0 3 7 (-12912544200996) true).map Grid.toRows)
private def box27686_31_gram186_right : Option (Grid 12) := box27686_31_gram186_rightRows.map Grid.ofRows
private theorem box27686_31_gram186_right_eq : splitChild? row27686Orientation.signs box27686_31_gram186_run0 0 0 3 7 (-12912544200996) true = box27686_31_gram186_right := by decide +kernel

private def box27686_31_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram186_left.bind (run row27686Orientation.signs 9 0x809191739073a04140319740507343717031))).map Grid.toRows)
private def box27686_31_gram187_run0 : Option (Grid 12) := box27686_31_gram187_run0Rows.map Grid.ofRows
private theorem box27686_31_gram187_run0_eq : (box27686_31_gram186_left.bind (run row27686Orientation.signs 9 0x809191739073a04140319740507343717031)) = box27686_31_gram187_run0 := by decide +kernel

private theorem box27686_31_gram187_run : box27686_31_gram186_left.bind (run row27686Orientation.signs 9 0x809191739073a04140319740507343717031) = box27686_31_gram187_run0 :=
  box27686_31_gram187_run0_eq

private def box27686_31_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram187_run0 0 0 1 10 (131267027983804) false).map Grid.toRows)
private def box27686_31_gram187_left : Option (Grid 12) := box27686_31_gram187_leftRows.map Grid.ofRows
private theorem box27686_31_gram187_left_eq : splitChild? row27686Orientation.signs box27686_31_gram187_run0 0 0 1 10 (131267027983804) false = box27686_31_gram187_left := by decide +kernel

private def box27686_31_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram187_run0 0 0 1 10 (131267027983804) true).map Grid.toRows)
private def box27686_31_gram187_right : Option (Grid 12) := box27686_31_gram187_rightRows.map Grid.ofRows
private theorem box27686_31_gram187_right_eq : splitChild? row27686Orientation.signs box27686_31_gram187_run0 0 0 1 10 (131267027983804) true = box27686_31_gram187_right := by decide +kernel

private def box27686_31_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram187_left.bind (run row27686Orientation.signs 17 0x73a88793a341a490987087a380a38793a983a341a041987087a380a3a471a051a341))).map Grid.toRows)
private def box27686_31_gram188_run0 : Option (Grid 12) := box27686_31_gram188_run0Rows.map Grid.ofRows
private theorem box27686_31_gram188_run0_eq : (box27686_31_gram187_left.bind (run row27686Orientation.signs 17 0x73a88793a341a490987087a380a38793a983a341a041987087a380a3a471a051a341)) = box27686_31_gram188_run0 := by decide +kernel

private theorem box27686_31_gram188_run : box27686_31_gram187_left.bind (run row27686Orientation.signs 17 0x73a88793a341a490987087a380a38793a983a341a041987087a380a3a471a051a341) = box27686_31_gram188_run0 :=
  box27686_31_gram188_run0_eq

def box27686_31_gram188 : Tree 12 := .close 17 0x73a88793a341a490987087a380a38793a983a341a041987087a380a3a471a051a341
private theorem box27686_31_gram188_checked : box27686_31_gram188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram187_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram188_run (by decide +kernel)

private def box27686_31_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram187_right.bind (run row27686Orientation.signs 2 0x87a3a341))).map Grid.toRows)
private def box27686_31_gram189_run0 : Option (Grid 12) := box27686_31_gram189_run0Rows.map Grid.ofRows
private theorem box27686_31_gram189_run0_eq : (box27686_31_gram187_right.bind (run row27686Orientation.signs 2 0x87a3a341)) = box27686_31_gram189_run0 := by decide +kernel

private theorem box27686_31_gram189_run : box27686_31_gram187_right.bind (run row27686Orientation.signs 2 0x87a3a341) = box27686_31_gram189_run0 :=
  box27686_31_gram189_run0_eq

private def box27686_31_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram189_run0 0 0 1 7 (-149208029405667) false).map Grid.toRows)
private def box27686_31_gram189_left : Option (Grid 12) := box27686_31_gram189_leftRows.map Grid.ofRows
private theorem box27686_31_gram189_left_eq : splitChild? row27686Orientation.signs box27686_31_gram189_run0 0 0 1 7 (-149208029405667) false = box27686_31_gram189_left := by decide +kernel

private def box27686_31_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram189_run0 0 0 1 7 (-149208029405667) true).map Grid.toRows)
private def box27686_31_gram189_right : Option (Grid 12) := box27686_31_gram189_rightRows.map Grid.ofRows
private theorem box27686_31_gram189_right_eq : splitChild? row27686Orientation.signs box27686_31_gram189_run0 0 0 1 7 (-149208029405667) true = box27686_31_gram189_right := by decide +kernel

private def box27686_31_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram189_left.bind (run row27686Orientation.signs 16 0xa094a0848493a983a0838073a371437173a88793987097408073a471a3717031))).map Grid.toRows)
private def box27686_31_gram190_run0 : Option (Grid 12) := box27686_31_gram190_run0Rows.map Grid.ofRows
private theorem box27686_31_gram190_run0_eq : (box27686_31_gram189_left.bind (run row27686Orientation.signs 16 0xa094a0848493a983a0838073a371437173a88793987097408073a471a3717031)) = box27686_31_gram190_run0 := by decide +kernel

private theorem box27686_31_gram190_run : box27686_31_gram189_left.bind (run row27686Orientation.signs 16 0xa094a0848493a983a0838073a371437173a88793987097408073a471a3717031) = box27686_31_gram190_run0 :=
  box27686_31_gram190_run0_eq

def box27686_31_gram190 : Tree 12 := .close 16 0xa094a0848493a983a0838073a371437173a88793987097408073a471a3717031
private theorem box27686_31_gram190_checked : box27686_31_gram190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram189_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram190_run (by decide +kernel)

private def box27686_31_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram189_right.bind (run row27686Orientation.signs 19 0xa094a983a073a37173a88793a371974073a8879340319870974087a38073a471a37143717031))).map Grid.toRows)
private def box27686_31_gram191_run0 : Option (Grid 12) := box27686_31_gram191_run0Rows.map Grid.ofRows
private theorem box27686_31_gram191_run0_eq : (box27686_31_gram189_right.bind (run row27686Orientation.signs 19 0xa094a983a073a37173a88793a371974073a8879340319870974087a38073a471a37143717031)) = box27686_31_gram191_run0 := by decide +kernel

private theorem box27686_31_gram191_run : box27686_31_gram189_right.bind (run row27686Orientation.signs 19 0xa094a983a073a37173a88793a371974073a8879340319870974087a38073a471a37143717031) = box27686_31_gram191_run0 :=
  box27686_31_gram191_run0_eq

def box27686_31_gram191 : Tree 12 := .close 19 0xa094a983a073a37173a88793a371974073a8879340319870974087a38073a471a37143717031
private theorem box27686_31_gram191_checked : box27686_31_gram191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram189_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram191_run (by decide +kernel)

def box27686_31_gram189 : Tree 12 := .split 2 0x87a3a341 1 7 (-149208029405667) box27686_31_gram190 box27686_31_gram191
private theorem box27686_31_gram189_checked : box27686_31_gram189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram187_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram189_run box27686_31_gram189_left_eq box27686_31_gram189_right_eq box27686_31_gram190_checked box27686_31_gram191_checked

def box27686_31_gram187 : Tree 12 := .split 9 0x809191739073a04140319740507343717031 1 10 (131267027983804) box27686_31_gram188 box27686_31_gram189
private theorem box27686_31_gram187_checked : box27686_31_gram187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram186_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram187_run box27686_31_gram187_left_eq box27686_31_gram187_right_eq box27686_31_gram188_checked box27686_31_gram189_checked

private def box27686_31_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram186_right.bind (run row27686Orientation.signs 10 0x9073974087a39073a34140319740507343717031))).map Grid.toRows)
private def box27686_31_gram192_run0 : Option (Grid 12) := box27686_31_gram192_run0Rows.map Grid.ofRows
private theorem box27686_31_gram192_run0_eq : (box27686_31_gram186_right.bind (run row27686Orientation.signs 10 0x9073974087a39073a34140319740507343717031)) = box27686_31_gram192_run0 := by decide +kernel

private theorem box27686_31_gram192_run : box27686_31_gram186_right.bind (run row27686Orientation.signs 10 0x9073974087a39073a34140319740507343717031) = box27686_31_gram192_run0 :=
  box27686_31_gram192_run0_eq

private def box27686_31_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram192_run0 0 0 1 10 (131267027983804) false).map Grid.toRows)
private def box27686_31_gram192_left : Option (Grid 12) := box27686_31_gram192_leftRows.map Grid.ofRows
private theorem box27686_31_gram192_left_eq : splitChild? row27686Orientation.signs box27686_31_gram192_run0 0 0 1 10 (131267027983804) false = box27686_31_gram192_left := by decide +kernel

private def box27686_31_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram192_run0 0 0 1 10 (131267027983804) true).map Grid.toRows)
private def box27686_31_gram192_right : Option (Grid 12) := box27686_31_gram192_rightRows.map Grid.ofRows
private theorem box27686_31_gram192_right_eq : splitChild? row27686Orientation.signs box27686_31_gram192_run0 0 0 1 10 (131267027983804) true = box27686_31_gram192_right := by decide +kernel

private def box27686_31_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram192_left.bind (run row27686Orientation.signs 17 0x73a88793a341a490987087a38793a9838073a341a041987087a38073a471a051a341))).map Grid.toRows)
private def box27686_31_gram193_run0 : Option (Grid 12) := box27686_31_gram193_run0Rows.map Grid.ofRows
private theorem box27686_31_gram193_run0_eq : (box27686_31_gram192_left.bind (run row27686Orientation.signs 17 0x73a88793a341a490987087a38793a9838073a341a041987087a38073a471a051a341)) = box27686_31_gram193_run0 := by decide +kernel

private theorem box27686_31_gram193_run : box27686_31_gram192_left.bind (run row27686Orientation.signs 17 0x73a88793a341a490987087a38793a9838073a341a041987087a38073a471a051a341) = box27686_31_gram193_run0 :=
  box27686_31_gram193_run0_eq

def box27686_31_gram193 : Tree 12 := .close 17 0x73a88793a341a490987087a38793a9838073a341a041987087a38073a471a051a341
private theorem box27686_31_gram193_checked : box27686_31_gram193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram192_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram193_run (by decide +kernel)

private def box27686_31_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram192_right.bind (run row27686Orientation.signs 8 0x987087938073987087a38073a341a051))).map Grid.toRows)
private def box27686_31_gram194_run0 : Option (Grid 12) := box27686_31_gram194_run0Rows.map Grid.ofRows
private theorem box27686_31_gram194_run0_eq : (box27686_31_gram192_right.bind (run row27686Orientation.signs 8 0x987087938073987087a38073a341a051)) = box27686_31_gram194_run0 := by decide +kernel

private theorem box27686_31_gram194_run : box27686_31_gram192_right.bind (run row27686Orientation.signs 8 0x987087938073987087a38073a341a051) = box27686_31_gram194_run0 :=
  box27686_31_gram194_run0_eq

private def box27686_31_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram194_run0 0 0 1 7 (-149208029405667) false).map Grid.toRows)
private def box27686_31_gram194_left : Option (Grid 12) := box27686_31_gram194_leftRows.map Grid.ofRows
private theorem box27686_31_gram194_left_eq : splitChild? row27686Orientation.signs box27686_31_gram194_run0 0 0 1 7 (-149208029405667) false = box27686_31_gram194_left := by decide +kernel

private def box27686_31_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram194_run0 0 0 1 7 (-149208029405667) true).map Grid.toRows)
private def box27686_31_gram194_right : Option (Grid 12) := box27686_31_gram194_rightRows.map Grid.ofRows
private theorem box27686_31_gram194_right_eq : splitChild? row27686Orientation.signs box27686_31_gram194_run0 0 0 1 7 (-149208029405667) true = box27686_31_gram194_right := by decide +kernel

private def box27686_31_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram194_left.bind (run row27686Orientation.signs 6 0xa094a983a341a041a4714371))).map Grid.toRows)
private def box27686_31_gram195_run0 : Option (Grid 12) := box27686_31_gram195_run0Rows.map Grid.ofRows
private theorem box27686_31_gram195_run0_eq : (box27686_31_gram194_left.bind (run row27686Orientation.signs 6 0xa094a983a341a041a4714371)) = box27686_31_gram195_run0 := by decide +kernel

private theorem box27686_31_gram195_run : box27686_31_gram194_left.bind (run row27686Orientation.signs 6 0xa094a983a341a041a4714371) = box27686_31_gram195_run0 :=
  box27686_31_gram195_run0_eq

def box27686_31_gram195 : Tree 12 := .close 6 0xa094a983a341a041a4714371
private theorem box27686_31_gram195_checked : box27686_31_gram195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram194_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram195_run (by decide +kernel)

private def box27686_31_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram194_right.bind (run row27686Orientation.signs 7 0xa094a983a341a0414031a4714371))).map Grid.toRows)
private def box27686_31_gram196_run0 : Option (Grid 12) := box27686_31_gram196_run0Rows.map Grid.ofRows
private theorem box27686_31_gram196_run0_eq : (box27686_31_gram194_right.bind (run row27686Orientation.signs 7 0xa094a983a341a0414031a4714371)) = box27686_31_gram196_run0 := by decide +kernel

private theorem box27686_31_gram196_run : box27686_31_gram194_right.bind (run row27686Orientation.signs 7 0xa094a983a341a0414031a4714371) = box27686_31_gram196_run0 :=
  box27686_31_gram196_run0_eq

def box27686_31_gram196 : Tree 12 := .close 7 0xa094a983a341a0414031a4714371
private theorem box27686_31_gram196_checked : box27686_31_gram196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram194_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram196_run (by decide +kernel)

def box27686_31_gram194 : Tree 12 := .split 8 0x987087938073987087a38073a341a051 1 7 (-149208029405667) box27686_31_gram195 box27686_31_gram196
private theorem box27686_31_gram194_checked : box27686_31_gram194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram192_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram194_run box27686_31_gram194_left_eq box27686_31_gram194_right_eq box27686_31_gram195_checked box27686_31_gram196_checked

def box27686_31_gram192 : Tree 12 := .split 10 0x9073974087a39073a34140319740507343717031 1 10 (131267027983804) box27686_31_gram193 box27686_31_gram194
private theorem box27686_31_gram192_checked : box27686_31_gram192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram186_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram192_run box27686_31_gram192_left_eq box27686_31_gram192_right_eq box27686_31_gram193_checked box27686_31_gram194_checked

def box27686_31_gram186 : Tree 12 := .split 2 0xa4719741 3 7 (-12912544200996) box27686_31_gram187 box27686_31_gram192
private theorem box27686_31_gram186_checked : box27686_31_gram186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram185_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram186_run box27686_31_gram186_left_eq box27686_31_gram186_right_eq box27686_31_gram187_checked box27686_31_gram192_checked

private def box27686_31_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram185_right.bind (run row27686Orientation.signs 5 0x97314031914375a14371))).map Grid.toRows)
private def box27686_31_gram197_run0 : Option (Grid 12) := box27686_31_gram197_run0Rows.map Grid.ofRows
private theorem box27686_31_gram197_run0_eq : (box27686_31_gram185_right.bind (run row27686Orientation.signs 5 0x97314031914375a14371)) = box27686_31_gram197_run0 := by decide +kernel

private theorem box27686_31_gram197_run : box27686_31_gram185_right.bind (run row27686Orientation.signs 5 0x97314031914375a14371) = box27686_31_gram197_run0 :=
  box27686_31_gram197_run0_eq

private def box27686_31_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram197_run0 0 0 3 7 (-12912544200996) false).map Grid.toRows)
private def box27686_31_gram197_left : Option (Grid 12) := box27686_31_gram197_leftRows.map Grid.ofRows
private theorem box27686_31_gram197_left_eq : splitChild? row27686Orientation.signs box27686_31_gram197_run0 0 0 3 7 (-12912544200996) false = box27686_31_gram197_left := by decide +kernel

private def box27686_31_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram197_run0 0 0 3 7 (-12912544200996) true).map Grid.toRows)
private def box27686_31_gram197_right : Option (Grid 12) := box27686_31_gram197_rightRows.map Grid.ofRows
private theorem box27686_31_gram197_right_eq : splitChild? row27686Orientation.signs box27686_31_gram197_run0 0 0 3 7 (-12912544200996) true = box27686_31_gram197_right := by decide +kernel

private def box27686_31_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram197_left.bind (run row27686Orientation.signs 10 0x9173907397409140907340319740507343717031))).map Grid.toRows)
private def box27686_31_gram198_run0 : Option (Grid 12) := box27686_31_gram198_run0Rows.map Grid.ofRows
private theorem box27686_31_gram198_run0_eq : (box27686_31_gram197_left.bind (run row27686Orientation.signs 10 0x9173907397409140907340319740507343717031)) = box27686_31_gram198_run0 := by decide +kernel

private theorem box27686_31_gram198_run : box27686_31_gram197_left.bind (run row27686Orientation.signs 10 0x9173907397409140907340319740507343717031) = box27686_31_gram198_run0 :=
  box27686_31_gram198_run0_eq

private def box27686_31_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram198_run0 0 0 1 10 (131267027983804) false).map Grid.toRows)
private def box27686_31_gram198_left : Option (Grid 12) := box27686_31_gram198_leftRows.map Grid.ofRows
private theorem box27686_31_gram198_left_eq : splitChild? row27686Orientation.signs box27686_31_gram198_run0 0 0 1 10 (131267027983804) false = box27686_31_gram198_left := by decide +kernel

private def box27686_31_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram198_run0 0 0 1 10 (131267027983804) true).map Grid.toRows)
private def box27686_31_gram198_right : Option (Grid 12) := box27686_31_gram198_rightRows.map Grid.ofRows
private theorem box27686_31_gram198_right_eq : splitChild? row27686Orientation.signs box27686_31_gram198_run0 0 0 1 10 (131267027983804) true = box27686_31_gram198_right := by decide +kernel

private def box27686_31_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram198_left.bind (run row27686Orientation.signs 18 0x84939840849398408493847184a78793987087a380a380919871a341a04187a3a471a371))).map Grid.toRows)
private def box27686_31_gram199_run0 : Option (Grid 12) := box27686_31_gram199_run0Rows.map Grid.ofRows
private theorem box27686_31_gram199_run0_eq : (box27686_31_gram198_left.bind (run row27686Orientation.signs 18 0x84939840849398408493847184a78793987087a380a380919871a341a04187a3a471a371)) = box27686_31_gram199_run0 := by decide +kernel

private theorem box27686_31_gram199_run : box27686_31_gram198_left.bind (run row27686Orientation.signs 18 0x84939840849398408493847184a78793987087a380a380919871a341a04187a3a471a371) = box27686_31_gram199_run0 :=
  box27686_31_gram199_run0_eq

private def box27686_31_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram199_run0 0 0 1 7 (-129777663727699) false).map Grid.toRows)
private def box27686_31_gram199_left : Option (Grid 12) := box27686_31_gram199_leftRows.map Grid.ofRows
private theorem box27686_31_gram199_left_eq : splitChild? row27686Orientation.signs box27686_31_gram199_run0 0 0 1 7 (-129777663727699) false = box27686_31_gram199_left := by decide +kernel

private def box27686_31_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram199_run0 0 0 1 7 (-129777663727699) true).map Grid.toRows)
private def box27686_31_gram199_right : Option (Grid 12) := box27686_31_gram199_rightRows.map Grid.ofRows
private theorem box27686_31_gram199_right_eq : splitChild? row27686Orientation.signs box27686_31_gram199_run0 0 0 1 7 (-129777663727699) true = box27686_31_gram199_right := by decide +kernel

private def box27686_31_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram199_left.bind (run row27686Orientation.signs 14 0xa41040a880a4a09480a38493a983a0739073a471a371437170319840))).map Grid.toRows)
private def box27686_31_gram200_run0 : Option (Grid 12) := box27686_31_gram200_run0Rows.map Grid.ofRows
private theorem box27686_31_gram200_run0_eq : (box27686_31_gram199_left.bind (run row27686Orientation.signs 14 0xa41040a880a4a09480a38493a983a0739073a471a371437170319840)) = box27686_31_gram200_run0 := by decide +kernel

private theorem box27686_31_gram200_run : box27686_31_gram199_left.bind (run row27686Orientation.signs 14 0xa41040a880a4a09480a38493a983a0739073a471a371437170319840) = box27686_31_gram200_run0 :=
  box27686_31_gram200_run0_eq

def box27686_31_gram200 : Tree 12 := .close 14 0xa41040a880a4a09480a38493a983a0739073a471a371437170319840
private theorem box27686_31_gram200_checked : box27686_31_gram200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram199_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram200_run (by decide +kernel)

private def box27686_31_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram199_right.bind (run row27686Orientation.signs 20 0x40a8a09480a38493a9839873a341a041403198a097a0a490a940a094a983a073a471a37143719840))).map Grid.toRows)
private def box27686_31_gram201_run0 : Option (Grid 12) := box27686_31_gram201_run0Rows.map Grid.ofRows
private theorem box27686_31_gram201_run0_eq : (box27686_31_gram199_right.bind (run row27686Orientation.signs 20 0x40a8a09480a38493a9839873a341a041403198a097a0a490a940a094a983a073a471a37143719840)) = box27686_31_gram201_run0 := by decide +kernel

private theorem box27686_31_gram201_run : box27686_31_gram199_right.bind (run row27686Orientation.signs 20 0x40a8a09480a38493a9839873a341a041403198a097a0a490a940a094a983a073a471a37143719840) = box27686_31_gram201_run0 :=
  box27686_31_gram201_run0_eq

def box27686_31_gram201 : Tree 12 := .close 20 0x40a8a09480a38493a9839873a341a041403198a097a0a490a940a094a983a073a471a37143719840
private theorem box27686_31_gram201_checked : box27686_31_gram201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram199_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram201_run (by decide +kernel)

def box27686_31_gram199 : Tree 12 := .split 18 0x84939840849398408493847184a78793987087a380a380919871a341a04187a3a471a371 1 7 (-129777663727699) box27686_31_gram200 box27686_31_gram201
private theorem box27686_31_gram199_checked : box27686_31_gram199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram198_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram199_run box27686_31_gram199_left_eq box27686_31_gram199_right_eq box27686_31_gram200_checked box27686_31_gram201_checked

private def box27686_31_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram198_right.bind (run row27686Orientation.signs 12 0x847184a787938493987087a380a38091a341a041a471a051))).map Grid.toRows)
private def box27686_31_gram202_run0 : Option (Grid 12) := box27686_31_gram202_run0Rows.map Grid.ofRows
private theorem box27686_31_gram202_run0_eq : (box27686_31_gram198_right.bind (run row27686Orientation.signs 12 0x847184a787938493987087a380a38091a341a041a471a051)) = box27686_31_gram202_run0 := by decide +kernel

private theorem box27686_31_gram202_run : box27686_31_gram198_right.bind (run row27686Orientation.signs 12 0x847184a787938493987087a380a38091a341a041a471a051) = box27686_31_gram202_run0 :=
  box27686_31_gram202_run0_eq

private def box27686_31_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram202_run0 0 0 1 7 (-129777663727699) false).map Grid.toRows)
private def box27686_31_gram202_left : Option (Grid 12) := box27686_31_gram202_leftRows.map Grid.ofRows
private theorem box27686_31_gram202_left_eq : splitChild? row27686Orientation.signs box27686_31_gram202_run0 0 0 1 7 (-129777663727699) false = box27686_31_gram202_left := by decide +kernel

private def box27686_31_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram202_run0 0 0 1 7 (-129777663727699) true).map Grid.toRows)
private def box27686_31_gram202_right : Option (Grid 12) := box27686_31_gram202_rightRows.map Grid.ofRows
private theorem box27686_31_gram202_right_eq : splitChild? row27686Orientation.signs box27686_31_gram202_run0 0 0 1 7 (-129777663727699) true = box27686_31_gram202_right := by decide +kernel

private def box27686_31_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram202_left.bind (run row27686Orientation.signs 32 0xb793b7539740b3a940a9a9b8a3b8ba98b375ba93b793b573b375b793b375b783b3a9a9b8b7a8ba81a940b1988793b19398739173817390739740b39887a3879398739073a341a04140319840974087a3849375a1a4718471a371437170319840))).map Grid.toRows)
private def box27686_31_gram203_run0 : Option (Grid 12) := box27686_31_gram203_run0Rows.map Grid.ofRows
private theorem box27686_31_gram203_run0_eq : (box27686_31_gram202_left.bind (run row27686Orientation.signs 32 0xb793b7539740b3a940a9a9b8a3b8ba98b375ba93b793b573b375b793b375b783b3a9a9b8b7a8ba81a940b1988793b19398739173817390739740b39887a3879398739073a341a04140319840974087a3849375a1a4718471a371437170319840)) = box27686_31_gram203_run0 := by decide +kernel

private def box27686_31_gram203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram203_run0.bind (run row27686Orientation.signs 16 0xb793b7539740b3a940a9a9b8a3b8ba98b375ba93b793b573b375b793b375b783))).map Grid.toRows)
private def box27686_31_gram203_run32 : Option (Grid 12) := box27686_31_gram203_run32Rows.map Grid.ofRows
private theorem box27686_31_gram203_run32_eq : (box27686_31_gram203_run0.bind (run row27686Orientation.signs 16 0xb793b7539740b3a940a9a9b8a3b8ba98b375ba93b793b573b375b793b375b783)) = box27686_31_gram203_run32 := by decide +kernel

private theorem box27686_31_gram203_run : box27686_31_gram202_left.bind (run row27686Orientation.signs 48 0xb793b7539740b3a940a9a9b8a3b8ba98b375ba93b793b573b375b793b375b783b3a9a9b8b7a8ba81a940b1988793b19398739173817390739740b39887a3879398739073a341a04140319840974087a3849375a1a4718471a371437170319840) = box27686_31_gram203_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0xb793b7539740b3a940a9a9b8a3b8ba98b375ba93b793b573b375b793b375b783b3a9a9b8b7a8ba81a940b1988793b19398739173817390739740b39887a3879398739073a341a04140319840974087a3849375a1a4718471a371437170319840 box27686_31_gram203_run0_eq (box27686_31_gram203_run32_eq)

def box27686_31_gram203 : Tree 12 := .close 48 0xb793b7539740b3a940a9a9b8a3b8ba98b375ba93b793b573b375b793b375b783b3a9a9b8b7a8ba81a940b1988793b19398739173817390739740b39887a3879398739073a341a04140319840974087a3849375a1a4718471a371437170319840
private theorem box27686_31_gram203_checked : box27686_31_gram203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram202_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram203_run (by decide +kernel)

private def box27686_31_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram202_right.bind (run row27686Orientation.signs 17 0xa94097409073a04140319840974084a787a38793849375a1a471a371437170319840))).map Grid.toRows)
private def box27686_31_gram204_run0 : Option (Grid 12) := box27686_31_gram204_run0Rows.map Grid.ofRows
private theorem box27686_31_gram204_run0_eq : (box27686_31_gram202_right.bind (run row27686Orientation.signs 17 0xa94097409073a04140319840974084a787a38793849375a1a471a371437170319840)) = box27686_31_gram204_run0 := by decide +kernel

private theorem box27686_31_gram204_run : box27686_31_gram202_right.bind (run row27686Orientation.signs 17 0xa94097409073a04140319840974084a787a38793849375a1a471a371437170319840) = box27686_31_gram204_run0 :=
  box27686_31_gram204_run0_eq

private def box27686_31_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram204_run0 0 0 3 7 (-18770738986534) false).map Grid.toRows)
private def box27686_31_gram204_left : Option (Grid 12) := box27686_31_gram204_leftRows.map Grid.ofRows
private theorem box27686_31_gram204_left_eq : splitChild? row27686Orientation.signs box27686_31_gram204_run0 0 0 3 7 (-18770738986534) false = box27686_31_gram204_left := by decide +kernel

private def box27686_31_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram204_run0 0 0 3 7 (-18770738986534) true).map Grid.toRows)
private def box27686_31_gram204_right : Option (Grid 12) := box27686_31_gram204_rightRows.map Grid.ofRows
private theorem box27686_31_gram204_right_eq : splitChild? row27686Orientation.signs box27686_31_gram204_run0 0 0 3 7 (-18770738986534) true = box27686_31_gram204_right := by decide +kernel

private def box27686_31_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram204_left.bind (run row27686Orientation.signs 32 0xb793b753b3a9a9b8b7a8b375b7a3ba93b7939873b573ba81a9409740b3a9b7a8b198b375b193ba83b783b5739073a0414031a940b3a9b398b79497a387a38793a983b7839873a073a371537143717031))).map Grid.toRows)
private def box27686_31_gram205_run0 : Option (Grid 12) := box27686_31_gram205_run0Rows.map Grid.ofRows
private theorem box27686_31_gram205_run0_eq : (box27686_31_gram204_left.bind (run row27686Orientation.signs 32 0xb793b753b3a9a9b8b7a8b375b7a3ba93b7939873b573ba81a9409740b3a9b7a8b198b375b193ba83b783b5739073a0414031a940b3a9b398b79497a387a38793a983b7839873a073a371537143717031)) = box27686_31_gram205_run0 := by decide +kernel

private def box27686_31_gram205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram205_run0.bind (run row27686Orientation.signs 8 0xb793b753b3a9a9b8b7a8b375b7a3ba93))).map Grid.toRows)
private def box27686_31_gram205_run32 : Option (Grid 12) := box27686_31_gram205_run32Rows.map Grid.ofRows
private theorem box27686_31_gram205_run32_eq : (box27686_31_gram205_run0.bind (run row27686Orientation.signs 8 0xb793b753b3a9a9b8b7a8b375b7a3ba93)) = box27686_31_gram205_run32 := by decide +kernel

private theorem box27686_31_gram205_run : box27686_31_gram204_left.bind (run row27686Orientation.signs 40 0xb793b753b3a9a9b8b7a8b375b7a3ba93b7939873b573ba81a9409740b3a9b7a8b198b375b193ba83b783b5739073a0414031a940b3a9b398b79497a387a38793a983b7839873a073a371537143717031) = box27686_31_gram205_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xb793b753b3a9a9b8b7a8b375b7a3ba93b7939873b573ba81a9409740b3a9b7a8b198b375b193ba83b783b5739073a0414031a940b3a9b398b79497a387a38793a983b7839873a073a371537143717031 box27686_31_gram205_run0_eq (box27686_31_gram205_run32_eq)

def box27686_31_gram205 : Tree 12 := .close 40 0xb793b753b3a9a9b8b7a8b375b7a3ba93b7939873b573ba81a9409740b3a9b7a8b198b375b193ba83b783b5739073a0414031a940b3a9b398b79497a387a38793a983b7839873a073a371537143717031
private theorem box27686_31_gram205_checked : box27686_31_gram205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram204_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram205_run (by decide +kernel)

private def box27686_31_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram204_right.bind (run row27686Orientation.signs 32 0xb973b753b3a9a9b8a3b8ba98b375ba93b793b7a8b375b793ba81a940b198b375b783b1839873b573817390739740b3a9b398b79497a387a38793a983b7839873a073a37153717031))).map Grid.toRows)
private def box27686_31_gram206_run0 : Option (Grid 12) := box27686_31_gram206_run0Rows.map Grid.ofRows
private theorem box27686_31_gram206_run0_eq : (box27686_31_gram204_right.bind (run row27686Orientation.signs 32 0xb973b753b3a9a9b8a3b8ba98b375ba93b793b7a8b375b793ba81a940b198b375b783b1839873b573817390739740b3a9b398b79497a387a38793a983b7839873a073a37153717031)) = box27686_31_gram206_run0 := by decide +kernel

private def box27686_31_gram206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram206_run0.bind (run row27686Orientation.signs 4 0xb973b753b3a9a9b8))).map Grid.toRows)
private def box27686_31_gram206_run32 : Option (Grid 12) := box27686_31_gram206_run32Rows.map Grid.ofRows
private theorem box27686_31_gram206_run32_eq : (box27686_31_gram206_run0.bind (run row27686Orientation.signs 4 0xb973b753b3a9a9b8)) = box27686_31_gram206_run32 := by decide +kernel

private theorem box27686_31_gram206_run : box27686_31_gram204_right.bind (run row27686Orientation.signs 36 0xb973b753b3a9a9b8a3b8ba98b375ba93b793b7a8b375b793ba81a940b198b375b783b1839873b573817390739740b3a9b398b79497a387a38793a983b7839873a073a37153717031) = box27686_31_gram206_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0xb973b753b3a9a9b8a3b8ba98b375ba93b793b7a8b375b793ba81a940b198b375b783b1839873b573817390739740b3a9b398b79497a387a38793a983b7839873a073a37153717031 box27686_31_gram206_run0_eq (box27686_31_gram206_run32_eq)

def box27686_31_gram206 : Tree 12 := .close 36 0xb973b753b3a9a9b8a3b8ba98b375ba93b793b7a8b375b793ba81a940b198b375b783b1839873b573817390739740b3a9b398b79497a387a38793a983b7839873a073a37153717031
private theorem box27686_31_gram206_checked : box27686_31_gram206.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram204_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram206_run (by decide +kernel)

def box27686_31_gram204 : Tree 12 := .split 17 0xa94097409073a04140319840974084a787a38793849375a1a471a371437170319840 3 7 (-18770738986534) box27686_31_gram205 box27686_31_gram206
private theorem box27686_31_gram204_checked : box27686_31_gram204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram202_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram204_run box27686_31_gram204_left_eq box27686_31_gram204_right_eq box27686_31_gram205_checked box27686_31_gram206_checked

def box27686_31_gram202 : Tree 12 := .split 12 0x847184a787938493987087a380a38091a341a041a471a051 1 7 (-129777663727699) box27686_31_gram203 box27686_31_gram204
private theorem box27686_31_gram202_checked : box27686_31_gram202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram198_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram202_run box27686_31_gram202_left_eq box27686_31_gram202_right_eq box27686_31_gram203_checked box27686_31_gram204_checked

def box27686_31_gram198 : Tree 12 := .split 10 0x9173907397409140907340319740507343717031 1 10 (131267027983804) box27686_31_gram199 box27686_31_gram202
private theorem box27686_31_gram198_checked : box27686_31_gram198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram197_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram198_run box27686_31_gram198_left_eq box27686_31_gram198_right_eq box27686_31_gram199_checked box27686_31_gram202_checked

private def box27686_31_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram197_right.bind (run row27686Orientation.signs 4 0x9173974050737031))).map Grid.toRows)
private def box27686_31_gram207_run0 : Option (Grid 12) := box27686_31_gram207_run0Rows.map Grid.ofRows
private theorem box27686_31_gram207_run0_eq : (box27686_31_gram197_right.bind (run row27686Orientation.signs 4 0x9173974050737031)) = box27686_31_gram207_run0 := by decide +kernel

private theorem box27686_31_gram207_run : box27686_31_gram197_right.bind (run row27686Orientation.signs 4 0x9173974050737031) = box27686_31_gram207_run0 :=
  box27686_31_gram207_run0_eq

private def box27686_31_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram207_run0 0 0 1 10 (131267027983804) false).map Grid.toRows)
private def box27686_31_gram207_left : Option (Grid 12) := box27686_31_gram207_leftRows.map Grid.ofRows
private theorem box27686_31_gram207_left_eq : splitChild? row27686Orientation.signs box27686_31_gram207_run0 0 0 1 10 (131267027983804) false = box27686_31_gram207_left := by decide +kernel

private def box27686_31_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram207_run0 0 0 1 10 (131267027983804) true).map Grid.toRows)
private def box27686_31_gram207_right : Option (Grid 12) := box27686_31_gram207_rightRows.map Grid.ofRows
private theorem box27686_31_gram207_right_eq : splitChild? row27686Orientation.signs box27686_31_gram207_run0 0 0 1 10 (131267027983804) true = box27686_31_gram207_right := by decide +kernel

private theorem box27686_31_gram208_run : box27686_31_gram207_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram207_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram207_left

private def box27686_31_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram207_left 0 0 1 7 (-129777663727699) false).map Grid.toRows)
private def box27686_31_gram208_left : Option (Grid 12) := box27686_31_gram208_leftRows.map Grid.ofRows
private theorem box27686_31_gram208_left_eq : splitChild? row27686Orientation.signs box27686_31_gram207_left 0 0 1 7 (-129777663727699) false = box27686_31_gram208_left := by decide +kernel

private def box27686_31_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram207_left 0 0 1 7 (-129777663727699) true).map Grid.toRows)
private def box27686_31_gram208_right : Option (Grid 12) := box27686_31_gram208_rightRows.map Grid.ofRows
private theorem box27686_31_gram208_right_eq : splitChild? row27686Orientation.signs box27686_31_gram207_left 0 0 1 7 (-129777663727699) true = box27686_31_gram208_right := by decide +kernel

private def box27686_31_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram208_left.bind (run row27686Orientation.signs 11 0xa094a98398739073987087a380a3a073a471a3717031))).map Grid.toRows)
private def box27686_31_gram209_run0 : Option (Grid 12) := box27686_31_gram209_run0Rows.map Grid.ofRows
private theorem box27686_31_gram209_run0_eq : (box27686_31_gram208_left.bind (run row27686Orientation.signs 11 0xa094a98398739073987087a380a3a073a471a3717031)) = box27686_31_gram209_run0 := by decide +kernel

private theorem box27686_31_gram209_run : box27686_31_gram208_left.bind (run row27686Orientation.signs 11 0xa094a98398739073987087a380a3a073a471a3717031) = box27686_31_gram209_run0 :=
  box27686_31_gram209_run0_eq

def box27686_31_gram209 : Tree 12 := .close 11 0xa094a98398739073987087a380a3a073a471a3717031
private theorem box27686_31_gram209_checked : box27686_31_gram209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram208_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram209_run (by decide +kernel)

private def box27686_31_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram208_right.bind (run row27686Orientation.signs 14 0xa094a9839873a341a0414031987087a380a3a073a471a37143717031))).map Grid.toRows)
private def box27686_31_gram210_run0 : Option (Grid 12) := box27686_31_gram210_run0Rows.map Grid.ofRows
private theorem box27686_31_gram210_run0_eq : (box27686_31_gram208_right.bind (run row27686Orientation.signs 14 0xa094a9839873a341a0414031987087a380a3a073a471a37143717031)) = box27686_31_gram210_run0 := by decide +kernel

private theorem box27686_31_gram210_run : box27686_31_gram208_right.bind (run row27686Orientation.signs 14 0xa094a9839873a341a0414031987087a380a3a073a471a37143717031) = box27686_31_gram210_run0 :=
  box27686_31_gram210_run0_eq

def box27686_31_gram210 : Tree 12 := .close 14 0xa094a9839873a341a0414031987087a380a3a073a471a37143717031
private theorem box27686_31_gram210_checked : box27686_31_gram210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram208_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram210_run (by decide +kernel)

def box27686_31_gram208 : Tree 12 := .split 0 0x0 1 7 (-129777663727699) box27686_31_gram209 box27686_31_gram210
private theorem box27686_31_gram208_checked : box27686_31_gram208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram207_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram208_run box27686_31_gram208_left_eq box27686_31_gram208_right_eq box27686_31_gram209_checked box27686_31_gram210_checked

private def box27686_31_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram207_right.bind (run row27686Orientation.signs 4 0x87a3a341a471a051))).map Grid.toRows)
private def box27686_31_gram211_run0 : Option (Grid 12) := box27686_31_gram211_run0Rows.map Grid.ofRows
private theorem box27686_31_gram211_run0_eq : (box27686_31_gram207_right.bind (run row27686Orientation.signs 4 0x87a3a341a471a051)) = box27686_31_gram211_run0 := by decide +kernel

private theorem box27686_31_gram211_run : box27686_31_gram207_right.bind (run row27686Orientation.signs 4 0x87a3a341a471a051) = box27686_31_gram211_run0 :=
  box27686_31_gram211_run0_eq

private def box27686_31_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram211_run0 0 0 1 7 (-129777663727699) false).map Grid.toRows)
private def box27686_31_gram211_left : Option (Grid 12) := box27686_31_gram211_leftRows.map Grid.ofRows
private theorem box27686_31_gram211_left_eq : splitChild? row27686Orientation.signs box27686_31_gram211_run0 0 0 1 7 (-129777663727699) false = box27686_31_gram211_left := by decide +kernel

private def box27686_31_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram211_run0 0 0 1 7 (-129777663727699) true).map Grid.toRows)
private def box27686_31_gram211_right : Option (Grid 12) := box27686_31_gram211_rightRows.map Grid.ofRows
private theorem box27686_31_gram211_right_eq : splitChild? row27686Orientation.signs box27686_31_gram211_run0 0 0 1 7 (-129777663727699) true = box27686_31_gram211_right := by decide +kernel

private def box27686_31_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram211_left.bind (run row27686Orientation.signs 31 0x87a0873070a973a880a7a0948793a98398739073a341a490a94097409810a983917390738073a341a04140319870974087a390738073a471a37143717031))).map Grid.toRows)
private def box27686_31_gram212_run0 : Option (Grid 12) := box27686_31_gram212_run0Rows.map Grid.ofRows
private theorem box27686_31_gram212_run0_eq : (box27686_31_gram211_left.bind (run row27686Orientation.signs 31 0x87a0873070a973a880a7a0948793a98398739073a341a490a94097409810a983917390738073a341a04140319870974087a390738073a471a37143717031)) = box27686_31_gram212_run0 := by decide +kernel

private theorem box27686_31_gram212_run : box27686_31_gram211_left.bind (run row27686Orientation.signs 31 0x87a0873070a973a880a7a0948793a98398739073a341a490a94097409810a983917390738073a341a04140319870974087a390738073a471a37143717031) = box27686_31_gram212_run0 :=
  box27686_31_gram212_run0_eq

def box27686_31_gram212 : Tree 12 := .close 31 0x87a0873070a973a880a7a0948793a98398739073a341a490a94097409810a983917390738073a341a04140319870974087a390738073a471a37143717031
private theorem box27686_31_gram212_checked : box27686_31_gram212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram211_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram212_run (by decide +kernel)

private def box27686_31_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram211_right.bind (run row27686Orientation.signs 32 0xb3a9b1988173a9408793b193b3a9b398a983987391739073a9409840974087a38493907380738471a341a041403184a787a3879375a19871a471a37143717031))).map Grid.toRows)
private def box27686_31_gram213_run0 : Option (Grid 12) := box27686_31_gram213_run0Rows.map Grid.ofRows
private theorem box27686_31_gram213_run0_eq : (box27686_31_gram211_right.bind (run row27686Orientation.signs 32 0xb3a9b1988173a9408793b193b3a9b398a983987391739073a9409840974087a38493907380738471a341a041403184a787a3879375a19871a471a37143717031)) = box27686_31_gram213_run0 := by decide +kernel

private theorem box27686_31_gram213_run : box27686_31_gram211_right.bind (run row27686Orientation.signs 32 0xb3a9b1988173a9408793b193b3a9b398a983987391739073a9409840974087a38493907380738471a341a041403184a787a3879375a19871a471a37143717031) = box27686_31_gram213_run0 :=
  box27686_31_gram213_run0_eq

private def box27686_31_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram213_run0 0 0 3 7 (-7054349415458) false).map Grid.toRows)
private def box27686_31_gram213_left : Option (Grid 12) := box27686_31_gram213_leftRows.map Grid.ofRows
private theorem box27686_31_gram213_left_eq : splitChild? row27686Orientation.signs box27686_31_gram213_run0 0 0 3 7 (-7054349415458) false = box27686_31_gram213_left := by decide +kernel

private def box27686_31_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram213_run0 0 0 3 7 (-7054349415458) true).map Grid.toRows)
private def box27686_31_gram213_right : Option (Grid 12) := box27686_31_gram213_rightRows.map Grid.ofRows
private theorem box27686_31_gram213_right_eq : splitChild? row27686Orientation.signs box27686_31_gram213_run0 0 0 3 7 (-7054349415458) true = box27686_31_gram213_right := by decide +kernel

private def box27686_31_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram213_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b3a8ba9852b6ba739873b573b273b732a9409740b3a9b7a8b375b2658793a983b783ba73b57352739073a34140313270a9409740b3a9b7a897a387a38793a983b783a0739073ba81a371537143717031))).map Grid.toRows)
private def box27686_31_gram214_run0 : Option (Grid 12) := box27686_31_gram214_run0Rows.map Grid.ofRows
private theorem box27686_31_gram214_run0_eq : (box27686_31_gram213_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b3a8ba9852b6ba739873b573b273b732a9409740b3a9b7a8b375b2658793a983b783ba73b57352739073a34140313270a9409740b3a9b7a897a387a38793a983b783a0739073ba81a371537143717031)) = box27686_31_gram214_run0 := by decide +kernel

private def box27686_31_gram214_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram214_run0.bind (run row27686Orientation.signs 12 0xb265b573b273b753b3a8ba9852b6ba739873b573b273b732))).map Grid.toRows)
private def box27686_31_gram214_run32 : Option (Grid 12) := box27686_31_gram214_run32Rows.map Grid.ofRows
private theorem box27686_31_gram214_run32_eq : (box27686_31_gram214_run0.bind (run row27686Orientation.signs 12 0xb265b573b273b753b3a8ba9852b6ba739873b573b273b732)) = box27686_31_gram214_run32 := by decide +kernel

private theorem box27686_31_gram214_run : box27686_31_gram213_left.bind (run row27686Orientation.signs 44 0xb265b573b273b753b3a8ba9852b6ba739873b573b273b732a9409740b3a9b7a8b375b2658793a983b783ba73b57352739073a34140313270a9409740b3a9b7a897a387a38793a983b783a0739073ba81a371537143717031) = box27686_31_gram214_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0xb265b573b273b753b3a8ba9852b6ba739873b573b273b732a9409740b3a9b7a8b375b2658793a983b783ba73b57352739073a34140313270a9409740b3a9b7a897a387a38793a983b783a0739073ba81a371537143717031 box27686_31_gram214_run0_eq (box27686_31_gram214_run32_eq)

def box27686_31_gram214 : Tree 12 := .close 44 0xb265b573b273b753b3a8ba9852b6ba739873b573b273b732a9409740b3a9b7a8b375b2658793a983b783ba73b57352739073a34140313270a9409740b3a9b7a897a387a38793a983b783a0739073ba81a371537143717031
private theorem box27686_31_gram214_checked : box27686_31_gram214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram213_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram214_run (by decide +kernel)

private def box27686_31_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram213_right.bind (run row27686Orientation.signs 21 0xa094a983a073a371703173a8a38787a38793a341a4909740a983a0739073a34140319740907343717031))).map Grid.toRows)
private def box27686_31_gram215_run0 : Option (Grid 12) := box27686_31_gram215_run0Rows.map Grid.ofRows
private theorem box27686_31_gram215_run0_eq : (box27686_31_gram213_right.bind (run row27686Orientation.signs 21 0xa094a983a073a371703173a8a38787a38793a341a4909740a983a0739073a34140319740907343717031)) = box27686_31_gram215_run0 := by decide +kernel

private theorem box27686_31_gram215_run : box27686_31_gram213_right.bind (run row27686Orientation.signs 21 0xa094a983a073a371703173a8a38787a38793a341a4909740a983a0739073a34140319740907343717031) = box27686_31_gram215_run0 :=
  box27686_31_gram215_run0_eq

def box27686_31_gram215 : Tree 12 := .close 21 0xa094a983a073a371703173a8a38787a38793a341a4909740a983a0739073a34140319740907343717031
private theorem box27686_31_gram215_checked : box27686_31_gram215.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram213_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram215_run (by decide +kernel)

def box27686_31_gram213 : Tree 12 := .split 32 0xb3a9b1988173a9408793b193b3a9b398a983987391739073a9409840974087a38493907380738471a341a041403184a787a3879375a19871a471a37143717031 3 7 (-7054349415458) box27686_31_gram214 box27686_31_gram215
private theorem box27686_31_gram213_checked : box27686_31_gram213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram211_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram213_run box27686_31_gram213_left_eq box27686_31_gram213_right_eq box27686_31_gram214_checked box27686_31_gram215_checked

def box27686_31_gram211 : Tree 12 := .split 4 0x87a3a341a471a051 1 7 (-129777663727699) box27686_31_gram212 box27686_31_gram213
private theorem box27686_31_gram211_checked : box27686_31_gram211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram207_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram211_run box27686_31_gram211_left_eq box27686_31_gram211_right_eq box27686_31_gram212_checked box27686_31_gram213_checked

def box27686_31_gram207 : Tree 12 := .split 4 0x9173974050737031 1 10 (131267027983804) box27686_31_gram208 box27686_31_gram211
private theorem box27686_31_gram207_checked : box27686_31_gram207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram197_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram207_run box27686_31_gram207_left_eq box27686_31_gram207_right_eq box27686_31_gram208_checked box27686_31_gram211_checked

def box27686_31_gram197 : Tree 12 := .split 5 0x97314031914375a14371 3 7 (-12912544200996) box27686_31_gram198 box27686_31_gram207
private theorem box27686_31_gram197_checked : box27686_31_gram197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram185_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram197_run box27686_31_gram197_left_eq box27686_31_gram197_right_eq box27686_31_gram198_checked box27686_31_gram207_checked

def box27686_31_gram185 : Tree 12 := .split 4 0x437575a154a1a941 1 7 (-139492846566683) box27686_31_gram186 box27686_31_gram197
theorem box27686_31_gram185_checked : box27686_31_gram185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram184_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram185_run box27686_31_gram185_left_eq box27686_31_gram185_right_eq box27686_31_gram186_checked box27686_31_gram197_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
