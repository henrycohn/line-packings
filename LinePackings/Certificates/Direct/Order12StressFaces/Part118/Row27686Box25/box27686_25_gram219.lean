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
private def box27686_25_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram167_right.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_25_gram219_run0 : Option (Grid 12) := box27686_25_gram219_run0Rows.map Grid.ofRows
private theorem box27686_25_gram219_run0_eq : (box27686_25_gram167_right.bind (run row27686Orientation.signs 1 0x9173)) = box27686_25_gram219_run0 := by decide +kernel

private theorem box27686_25_gram219_run : box27686_25_gram167_right.bind (run row27686Orientation.signs 1 0x9173) = box27686_25_gram219_run0 :=
  box27686_25_gram219_run0_eq

private def box27686_25_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram219_run0 0 0 1 10 (140544712837054) false).map Grid.toRows)
private def box27686_25_gram219_left : Option (Grid 12) := box27686_25_gram219_leftRows.map Grid.ofRows
private theorem box27686_25_gram219_left_eq : splitChild? row27686Orientation.signs box27686_25_gram219_run0 0 0 1 10 (140544712837054) false = box27686_25_gram219_left := by decide +kernel

private def box27686_25_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram219_run0 0 0 1 10 (140544712837054) true).map Grid.toRows)
private def box27686_25_gram219_right : Option (Grid 12) := box27686_25_gram219_rightRows.map Grid.ofRows
private theorem box27686_25_gram219_right_eq : splitChild? row27686Orientation.signs box27686_25_gram219_run0 0 0 1 10 (140544712837054) true = box27686_25_gram219_right := by decide +kernel

private def box27686_25_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram219_left.bind (run row27686Orientation.signs 4 0x437575a154a1a941))).map Grid.toRows)
private def box27686_25_gram220_run0 : Option (Grid 12) := box27686_25_gram220_run0Rows.map Grid.ofRows
private theorem box27686_25_gram220_run0_eq : (box27686_25_gram219_left.bind (run row27686Orientation.signs 4 0x437575a154a1a941)) = box27686_25_gram220_run0 := by decide +kernel

private theorem box27686_25_gram220_run : box27686_25_gram219_left.bind (run row27686Orientation.signs 4 0x437575a154a1a941) = box27686_25_gram220_run0 :=
  box27686_25_gram220_run0_eq

private def box27686_25_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram220_run0 0 0 1 7 (-139550024769679) false).map Grid.toRows)
private def box27686_25_gram220_left : Option (Grid 12) := box27686_25_gram220_leftRows.map Grid.ofRows
private theorem box27686_25_gram220_left_eq : splitChild? row27686Orientation.signs box27686_25_gram220_run0 0 0 1 7 (-139550024769679) false = box27686_25_gram220_left := by decide +kernel

private def box27686_25_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram220_run0 0 0 1 7 (-139550024769679) true).map Grid.toRows)
private def box27686_25_gram220_right : Option (Grid 12) := box27686_25_gram220_rightRows.map Grid.ofRows
private theorem box27686_25_gram220_right_eq : splitChild? row27686Orientation.signs box27686_25_gram220_run0 0 0 1 7 (-139550024769679) true = box27686_25_gram220_right := by decide +kernel

private def box27686_25_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram220_left.bind (run row27686Orientation.signs 7 0x87a3a051a3415073a47143717031))).map Grid.toRows)
private def box27686_25_gram221_run0 : Option (Grid 12) := box27686_25_gram221_run0Rows.map Grid.ofRows
private theorem box27686_25_gram221_run0_eq : (box27686_25_gram220_left.bind (run row27686Orientation.signs 7 0x87a3a051a3415073a47143717031)) = box27686_25_gram221_run0 := by decide +kernel

private theorem box27686_25_gram221_run : box27686_25_gram220_left.bind (run row27686Orientation.signs 7 0x87a3a051a3415073a47143717031) = box27686_25_gram221_run0 :=
  box27686_25_gram221_run0_eq

private def box27686_25_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram221_run0 0 0 3 7 (7877775931097) false).map Grid.toRows)
private def box27686_25_gram221_left : Option (Grid 12) := box27686_25_gram221_leftRows.map Grid.ofRows
private theorem box27686_25_gram221_left_eq : splitChild? row27686Orientation.signs box27686_25_gram221_run0 0 0 3 7 (7877775931097) false = box27686_25_gram221_left := by decide +kernel

private def box27686_25_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram221_run0 0 0 3 7 (7877775931097) true).map Grid.toRows)
private def box27686_25_gram221_right : Option (Grid 12) := box27686_25_gram221_rightRows.map Grid.ofRows
private theorem box27686_25_gram221_right_eq : splitChild? row27686Orientation.signs box27686_25_gram221_run0 0 0 3 7 (7877775931097) true = box27686_25_gram221_right := by decide +kernel

private def box27686_25_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram221_left.bind (run row27686Orientation.signs 8 0x9740907397408073403187a343717031))).map Grid.toRows)
private def box27686_25_gram222_run0 : Option (Grid 12) := box27686_25_gram222_run0Rows.map Grid.ofRows
private theorem box27686_25_gram222_run0_eq : (box27686_25_gram221_left.bind (run row27686Orientation.signs 8 0x9740907397408073403187a343717031)) = box27686_25_gram222_run0 := by decide +kernel

private theorem box27686_25_gram222_run : box27686_25_gram221_left.bind (run row27686Orientation.signs 8 0x9740907397408073403187a343717031) = box27686_25_gram222_run0 :=
  box27686_25_gram222_run0_eq

private def box27686_25_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram222_run0 0 0 1 10 (129203739988456) false).map Grid.toRows)
private def box27686_25_gram222_left : Option (Grid 12) := box27686_25_gram222_leftRows.map Grid.ofRows
private theorem box27686_25_gram222_left_eq : splitChild? row27686Orientation.signs box27686_25_gram222_run0 0 0 1 10 (129203739988456) false = box27686_25_gram222_left := by decide +kernel

private def box27686_25_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram222_run0 0 0 1 10 (129203739988456) true).map Grid.toRows)
private def box27686_25_gram222_right : Option (Grid 12) := box27686_25_gram222_rightRows.map Grid.ofRows
private theorem box27686_25_gram222_right_eq : splitChild? row27686Orientation.signs box27686_25_gram222_run0 0 0 1 10 (129203739988456) true = box27686_25_gram222_right := by decide +kernel

private def box27686_25_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram222_left.bind (run row27686Orientation.signs 11 0xa094a983a073a341a490a983a073a471a051a3419870))).map Grid.toRows)
private def box27686_25_gram223_run0 : Option (Grid 12) := box27686_25_gram223_run0Rows.map Grid.ofRows
private theorem box27686_25_gram223_run0_eq : (box27686_25_gram222_left.bind (run row27686Orientation.signs 11 0xa094a983a073a341a490a983a073a471a051a3419870)) = box27686_25_gram223_run0 := by decide +kernel

private theorem box27686_25_gram223_run : box27686_25_gram222_left.bind (run row27686Orientation.signs 11 0xa094a983a073a341a490a983a073a471a051a3419870) = box27686_25_gram223_run0 :=
  box27686_25_gram223_run0_eq

def box27686_25_gram223 : Tree 12 := .close 11 0xa094a983a073a341a490a983a073a471a051a3419870
private theorem box27686_25_gram223_checked : box27686_25_gram223.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram222_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram223_run (by decide +kernel)

private def box27686_25_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram222_right.bind (run row27686Orientation.signs 7 0x8793987087938073987087a3a341))).map Grid.toRows)
private def box27686_25_gram224_run0 : Option (Grid 12) := box27686_25_gram224_run0Rows.map Grid.ofRows
private theorem box27686_25_gram224_run0_eq : (box27686_25_gram222_right.bind (run row27686Orientation.signs 7 0x8793987087938073987087a3a341)) = box27686_25_gram224_run0 := by decide +kernel

private theorem box27686_25_gram224_run : box27686_25_gram222_right.bind (run row27686Orientation.signs 7 0x8793987087938073987087a3a341) = box27686_25_gram224_run0 :=
  box27686_25_gram224_run0_eq

private def box27686_25_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram224_run0 0 0 1 7 (-150393653584589) false).map Grid.toRows)
private def box27686_25_gram224_left : Option (Grid 12) := box27686_25_gram224_leftRows.map Grid.ofRows
private theorem box27686_25_gram224_left_eq : splitChild? row27686Orientation.signs box27686_25_gram224_run0 0 0 1 7 (-150393653584589) false = box27686_25_gram224_left := by decide +kernel

private def box27686_25_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram224_run0 0 0 1 7 (-150393653584589) true).map Grid.toRows)
private def box27686_25_gram224_right : Option (Grid 12) := box27686_25_gram224_rightRows.map Grid.ofRows
private theorem box27686_25_gram224_right_eq : splitChild? row27686Orientation.signs box27686_25_gram224_run0 0 0 1 7 (-150393653584589) true = box27686_25_gram224_right := by decide +kernel

private def box27686_25_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram224_left.bind (run row27686Orientation.signs 4 0x73a8a37575a17531))).map Grid.toRows)
private def box27686_25_gram225_run0 : Option (Grid 12) := box27686_25_gram225_run0Rows.map Grid.ofRows
private theorem box27686_25_gram225_run0_eq : (box27686_25_gram224_left.bind (run row27686Orientation.signs 4 0x73a8a37575a17531)) = box27686_25_gram225_run0 := by decide +kernel

private theorem box27686_25_gram225_run : box27686_25_gram224_left.bind (run row27686Orientation.signs 4 0x73a8a37575a17531) = box27686_25_gram225_run0 :=
  box27686_25_gram225_run0_eq

def box27686_25_gram225 : Tree 12 := .close 4 0x73a8a37575a17531
private theorem box27686_25_gram225_checked : box27686_25_gram225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram224_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram225_run (by decide +kernel)

private def box27686_25_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram224_right.bind (run row27686Orientation.signs 2 0x73a8a371))).map Grid.toRows)
private def box27686_25_gram226_run0 : Option (Grid 12) := box27686_25_gram226_run0Rows.map Grid.ofRows
private theorem box27686_25_gram226_run0_eq : (box27686_25_gram224_right.bind (run row27686Orientation.signs 2 0x73a8a371)) = box27686_25_gram226_run0 := by decide +kernel

private theorem box27686_25_gram226_run : box27686_25_gram224_right.bind (run row27686Orientation.signs 2 0x73a8a371) = box27686_25_gram226_run0 :=
  box27686_25_gram226_run0_eq

def box27686_25_gram226 : Tree 12 := .close 2 0x73a8a371
private theorem box27686_25_gram226_checked : box27686_25_gram226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram224_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram226_run (by decide +kernel)

def box27686_25_gram224 : Tree 12 := .split 7 0x8793987087938073987087a3a341 1 7 (-150393653584589) box27686_25_gram225 box27686_25_gram226
private theorem box27686_25_gram224_checked : box27686_25_gram224.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram222_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram224_run box27686_25_gram224_left_eq box27686_25_gram224_right_eq box27686_25_gram225_checked box27686_25_gram226_checked

def box27686_25_gram222 : Tree 12 := .split 8 0x9740907397408073403187a343717031 1 10 (129203739988456) box27686_25_gram223 box27686_25_gram224
private theorem box27686_25_gram222_checked : box27686_25_gram222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram221_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram222_run box27686_25_gram222_left_eq box27686_25_gram222_right_eq box27686_25_gram223_checked box27686_25_gram224_checked

private def box27686_25_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram221_right.bind (run row27686Orientation.signs 32 0x917497a3a9839173a34197a0a490a370a94073a88793a983a0739073a341a4909870974087a38793a983a0739073a34140319870a370974087a3807343717031))).map Grid.toRows)
private def box27686_25_gram227_run0 : Option (Grid 12) := box27686_25_gram227_run0Rows.map Grid.ofRows
private theorem box27686_25_gram227_run0_eq : (box27686_25_gram221_right.bind (run row27686Orientation.signs 32 0x917497a3a9839173a34197a0a490a370a94073a88793a983a0739073a341a4909870974087a38793a983a0739073a34140319870a370974087a3807343717031)) = box27686_25_gram227_run0 := by decide +kernel

private theorem box27686_25_gram227_run : box27686_25_gram221_right.bind (run row27686Orientation.signs 32 0x917497a3a9839173a34197a0a490a370a94073a88793a983a0739073a341a4909870974087a38793a983a0739073a34140319870a370974087a3807343717031) = box27686_25_gram227_run0 :=
  box27686_25_gram227_run0_eq

def box27686_25_gram227 : Tree 12 := .close 32 0x917497a3a9839173a34197a0a490a370a94073a88793a983a0739073a341a4909870974087a38793a983a0739073a34140319870a370974087a3807343717031
private theorem box27686_25_gram227_checked : box27686_25_gram227.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram221_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram227_run (by decide +kernel)

def box27686_25_gram221 : Tree 12 := .split 7 0x87a3a051a3415073a47143717031 3 7 (7877775931097) box27686_25_gram222 box27686_25_gram227
private theorem box27686_25_gram221_checked : box27686_25_gram221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram220_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram221_run box27686_25_gram221_left_eq box27686_25_gram221_right_eq box27686_25_gram222_checked box27686_25_gram227_checked

private def box27686_25_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram220_right.bind (run row27686Orientation.signs 2 0xa4719741))).map Grid.toRows)
private def box27686_25_gram228_run0 : Option (Grid 12) := box27686_25_gram228_run0Rows.map Grid.ofRows
private theorem box27686_25_gram228_run0_eq : (box27686_25_gram220_right.bind (run row27686Orientation.signs 2 0xa4719741)) = box27686_25_gram228_run0 := by decide +kernel

private theorem box27686_25_gram228_run : box27686_25_gram220_right.bind (run row27686Orientation.signs 2 0xa4719741) = box27686_25_gram228_run0 :=
  box27686_25_gram228_run0_eq

private def box27686_25_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram228_run0 0 0 3 7 (7877775931097) false).map Grid.toRows)
private def box27686_25_gram228_left : Option (Grid 12) := box27686_25_gram228_leftRows.map Grid.ofRows
private theorem box27686_25_gram228_left_eq : splitChild? row27686Orientation.signs box27686_25_gram228_run0 0 0 3 7 (7877775931097) false = box27686_25_gram228_left := by decide +kernel

private def box27686_25_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram228_run0 0 0 3 7 (7877775931097) true).map Grid.toRows)
private def box27686_25_gram228_right : Option (Grid 12) := box27686_25_gram228_rightRows.map Grid.ofRows
private theorem box27686_25_gram228_right_eq : splitChild? row27686Orientation.signs box27686_25_gram228_run0 0 0 3 7 (7877775931097) true = box27686_25_gram228_right := by decide +kernel

private def box27686_25_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram228_left.bind (run row27686Orientation.signs 9 0x974090739740907397404031507343717031))).map Grid.toRows)
private def box27686_25_gram229_run0 : Option (Grid 12) := box27686_25_gram229_run0Rows.map Grid.ofRows
private theorem box27686_25_gram229_run0_eq : (box27686_25_gram228_left.bind (run row27686Orientation.signs 9 0x974090739740907397404031507343717031)) = box27686_25_gram229_run0 := by decide +kernel

private theorem box27686_25_gram229_run : box27686_25_gram228_left.bind (run row27686Orientation.signs 9 0x974090739740907397404031507343717031) = box27686_25_gram229_run0 :=
  box27686_25_gram229_run0_eq

private def box27686_25_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram229_run0 0 0 1 10 (129203739988456) false).map Grid.toRows)
private def box27686_25_gram229_left : Option (Grid 12) := box27686_25_gram229_leftRows.map Grid.ofRows
private theorem box27686_25_gram229_left_eq : splitChild? row27686Orientation.signs box27686_25_gram229_run0 0 0 1 10 (129203739988456) false = box27686_25_gram229_left := by decide +kernel

private def box27686_25_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram229_run0 0 0 1 10 (129203739988456) true).map Grid.toRows)
private def box27686_25_gram229_right : Option (Grid 12) := box27686_25_gram229_rightRows.map Grid.ofRows
private theorem box27686_25_gram229_right_eq : splitChild? row27686Orientation.signs box27686_25_gram229_run0 0 0 1 10 (129203739988456) true = box27686_25_gram229_right := by decide +kernel

private def box27686_25_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram229_left.bind (run row27686Orientation.signs 32 0x70a880a791a490a4a094917497a38793a9839873a0738073a341a490a94087a3a983a0739073a341a490984084a797a387a387938493a9838073a341a490984087a387938493a98380738471a341a490984084a787938493a9838073984084a7879384938073984084a787938493984084a7879384938073984084a7879384938073987087938073987087a38073a341a041a94087a3a471a371a051a341))).map Grid.toRows)
private def box27686_25_gram230_run0 : Option (Grid 12) := box27686_25_gram230_run0Rows.map Grid.ofRows
private theorem box27686_25_gram230_run0_eq : (box27686_25_gram229_left.bind (run row27686Orientation.signs 32 0x70a880a791a490a4a094917497a38793a9839873a0738073a341a490a94087a3a983a0739073a341a490984084a797a387a387938493a9838073a341a490984087a387938493a98380738471a341a490984084a787938493a9838073984084a7879384938073984084a787938493984084a7879384938073984084a7879384938073987087938073987087a38073a341a041a94087a3a471a371a051a341)) = box27686_25_gram230_run0 := by decide +kernel

private def box27686_25_gram230_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram230_run0.bind (run row27686Orientation.signs 32 0x70a880a791a490a4a094917497a38793a9839873a0738073a341a490a94087a3a983a0739073a341a490984084a797a387a387938493a9838073a341a490984087a387938493a98380738471a341a490984084a787938493a98380739840))).map Grid.toRows)
private def box27686_25_gram230_run32 : Option (Grid 12) := box27686_25_gram230_run32Rows.map Grid.ofRows
private theorem box27686_25_gram230_run32_eq : (box27686_25_gram230_run0.bind (run row27686Orientation.signs 32 0x70a880a791a490a4a094917497a38793a9839873a0738073a341a490a94087a3a983a0739073a341a490984084a797a387a387938493a9838073a341a490984087a387938493a98380738471a341a490984084a787938493a98380739840)) = box27686_25_gram230_run32 := by decide +kernel

private def box27686_25_gram230_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram230_run32.bind (run row27686Orientation.signs 15 0x70a880a791a490a4a094917497a38793a9839873a0738073a341a490a940))).map Grid.toRows)
private def box27686_25_gram230_run64 : Option (Grid 12) := box27686_25_gram230_run64Rows.map Grid.ofRows
private theorem box27686_25_gram230_run64_eq : (box27686_25_gram230_run32.bind (run row27686Orientation.signs 15 0x70a880a791a490a4a094917497a38793a9839873a0738073a341a490a940)) = box27686_25_gram230_run64 := by decide +kernel

private theorem box27686_25_gram230_run : box27686_25_gram229_left.bind (run row27686Orientation.signs 79 0x70a880a791a490a4a094917497a38793a9839873a0738073a341a490a94087a3a983a0739073a341a490984084a797a387a387938493a9838073a341a490984087a387938493a98380738471a341a490984084a787938493a9838073984084a7879384938073984084a787938493984084a7879384938073984084a7879384938073987087938073987087a38073a341a041a94087a3a471a371a051a341) = box27686_25_gram230_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0x70a880a791a490a4a094917497a38793a9839873a0738073a341a490a94087a3a983a0739073a341a490984084a797a387a387938493a9838073a341a490984087a387938493a98380738471a341a490984084a787938493a9838073984084a7879384938073984084a787938493984084a7879384938073984084a7879384938073987087938073987087a38073a341a041a94087a3a471a371a051a341 box27686_25_gram230_run0_eq (run_from_eq row27686Orientation.signs 32 15 0x70a880a791a490a4a094917497a38793a9839873a0738073a341a490a94087a3a983a0739073a341a490984084a797a387a387938493a9838073a341a490984087a387938493a98380738471a341a490984084a787938493a98380739840 box27686_25_gram230_run32_eq (box27686_25_gram230_run64_eq))

private def box27686_25_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram230_run64 0 0 1 7 (-128706395954769) false).map Grid.toRows)
private def box27686_25_gram230_left : Option (Grid 12) := box27686_25_gram230_leftRows.map Grid.ofRows
private theorem box27686_25_gram230_left_eq : splitChild? row27686Orientation.signs box27686_25_gram230_run64 0 0 1 7 (-128706395954769) false = box27686_25_gram230_left := by decide +kernel

private def box27686_25_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram230_run64 0 0 1 7 (-128706395954769) true).map Grid.toRows)
private def box27686_25_gram230_right : Option (Grid 12) := box27686_25_gram230_rightRows.map Grid.ofRows
private theorem box27686_25_gram230_right_eq : splitChild? row27686Orientation.signs box27686_25_gram230_run64 0 0 1 7 (-128706395954769) true = box27686_25_gram230_right := by decide +kernel

private def box27686_25_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram230_left.bind (run row27686Orientation.signs 2 0x973197a0))).map Grid.toRows)
private def box27686_25_gram231_run0 : Option (Grid 12) := box27686_25_gram231_run0Rows.map Grid.ofRows
private theorem box27686_25_gram231_run0_eq : (box27686_25_gram230_left.bind (run row27686Orientation.signs 2 0x973197a0)) = box27686_25_gram231_run0 := by decide +kernel

private theorem box27686_25_gram231_run : box27686_25_gram230_left.bind (run row27686Orientation.signs 2 0x973197a0) = box27686_25_gram231_run0 :=
  box27686_25_gram231_run0_eq

def box27686_25_gram231 : Tree 12 := .close 2 0x973197a0
private theorem box27686_25_gram231_checked : box27686_25_gram231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram230_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram231_run (by decide +kernel)

private def box27686_25_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram230_right.bind (run row27686Orientation.signs 3 0x8073703187a0))).map Grid.toRows)
private def box27686_25_gram232_run0 : Option (Grid 12) := box27686_25_gram232_run0Rows.map Grid.ofRows
private theorem box27686_25_gram232_run0_eq : (box27686_25_gram230_right.bind (run row27686Orientation.signs 3 0x8073703187a0)) = box27686_25_gram232_run0 := by decide +kernel

private theorem box27686_25_gram232_run : box27686_25_gram230_right.bind (run row27686Orientation.signs 3 0x8073703187a0) = box27686_25_gram232_run0 :=
  box27686_25_gram232_run0_eq

def box27686_25_gram232 : Tree 12 := .close 3 0x8073703187a0
private theorem box27686_25_gram232_checked : box27686_25_gram232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram230_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram232_run (by decide +kernel)

def box27686_25_gram230 : Tree 12 := .split 79 0x70a880a791a490a4a094917497a38793a9839873a0738073a341a490a94087a3a983a0739073a341a490984084a797a387a387938493a9838073a341a490984087a387938493a98380738471a341a490984084a787938493a9838073984084a7879384938073984084a787938493984084a7879384938073984084a7879384938073987087938073987087a38073a341a041a94087a3a471a371a051a341 1 7 (-128706395954769) box27686_25_gram231 box27686_25_gram232
private theorem box27686_25_gram230_checked : box27686_25_gram230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram229_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram230_run box27686_25_gram230_left_eq box27686_25_gram230_right_eq box27686_25_gram231_checked box27686_25_gram232_checked

private def box27686_25_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram229_right.bind (run row27686Orientation.signs 2 0x87a3a341))).map Grid.toRows)
private def box27686_25_gram233_run0 : Option (Grid 12) := box27686_25_gram233_run0Rows.map Grid.ofRows
private theorem box27686_25_gram233_run0_eq : (box27686_25_gram229_right.bind (run row27686Orientation.signs 2 0x87a3a341)) = box27686_25_gram233_run0 := by decide +kernel

private theorem box27686_25_gram233_run : box27686_25_gram229_right.bind (run row27686Orientation.signs 2 0x87a3a341) = box27686_25_gram233_run0 :=
  box27686_25_gram233_run0_eq

private def box27686_25_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram233_run0 0 0 1 7 (-128706395954769) false).map Grid.toRows)
private def box27686_25_gram233_left : Option (Grid 12) := box27686_25_gram233_leftRows.map Grid.ofRows
private theorem box27686_25_gram233_left_eq : splitChild? row27686Orientation.signs box27686_25_gram233_run0 0 0 1 7 (-128706395954769) false = box27686_25_gram233_left := by decide +kernel

private def box27686_25_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram233_run0 0 0 1 7 (-128706395954769) true).map Grid.toRows)
private def box27686_25_gram233_right : Option (Grid 12) := box27686_25_gram233_rightRows.map Grid.ofRows
private theorem box27686_25_gram233_right_eq : splitChild? row27686Orientation.signs box27686_25_gram233_run0 0 0 1 7 (-128706395954769) true = box27686_25_gram233_right := by decide +kernel

private def box27686_25_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram233_left.bind (run row27686Orientation.signs 13 0xa094a9839073a34197409810a07380739143a471a37143717031))).map Grid.toRows)
private def box27686_25_gram234_run0 : Option (Grid 12) := box27686_25_gram234_run0Rows.map Grid.ofRows
private theorem box27686_25_gram234_run0_eq : (box27686_25_gram233_left.bind (run row27686Orientation.signs 13 0xa094a9839073a34197409810a07380739143a471a37143717031)) = box27686_25_gram234_run0 := by decide +kernel

private theorem box27686_25_gram234_run : box27686_25_gram233_left.bind (run row27686Orientation.signs 13 0xa094a9839073a34197409810a07380739143a471a37143717031) = box27686_25_gram234_run0 :=
  box27686_25_gram234_run0_eq

def box27686_25_gram234 : Tree 12 := .close 13 0xa094a9839073a34197409810a07380739143a471a37143717031
private theorem box27686_25_gram234_checked : box27686_25_gram234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram233_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram234_run (by decide +kernel)

private def box27686_25_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram233_right.bind (run row27686Orientation.signs 15 0xa094a9839873a073981087a391738073a341403187a3a471a37143717031))).map Grid.toRows)
private def box27686_25_gram235_run0 : Option (Grid 12) := box27686_25_gram235_run0Rows.map Grid.ofRows
private theorem box27686_25_gram235_run0_eq : (box27686_25_gram233_right.bind (run row27686Orientation.signs 15 0xa094a9839873a073981087a391738073a341403187a3a471a37143717031)) = box27686_25_gram235_run0 := by decide +kernel

private theorem box27686_25_gram235_run : box27686_25_gram233_right.bind (run row27686Orientation.signs 15 0xa094a9839873a073981087a391738073a341403187a3a471a37143717031) = box27686_25_gram235_run0 :=
  box27686_25_gram235_run0_eq

def box27686_25_gram235 : Tree 12 := .close 15 0xa094a9839873a073981087a391738073a341403187a3a471a37143717031
private theorem box27686_25_gram235_checked : box27686_25_gram235.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram233_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram235_run (by decide +kernel)

def box27686_25_gram233 : Tree 12 := .split 2 0x87a3a341 1 7 (-128706395954769) box27686_25_gram234 box27686_25_gram235
private theorem box27686_25_gram233_checked : box27686_25_gram233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram229_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram233_run box27686_25_gram233_left_eq box27686_25_gram233_right_eq box27686_25_gram234_checked box27686_25_gram235_checked

def box27686_25_gram229 : Tree 12 := .split 9 0x974090739740907397404031507343717031 1 10 (129203739988456) box27686_25_gram230 box27686_25_gram233
private theorem box27686_25_gram229_checked : box27686_25_gram229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram228_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram229_run box27686_25_gram229_left_eq box27686_25_gram229_right_eq box27686_25_gram230_checked box27686_25_gram233_checked

private def box27686_25_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram228_right.bind (run row27686Orientation.signs 11 0x9073974090738073974087a3a3414031507343717031))).map Grid.toRows)
private def box27686_25_gram236_run0 : Option (Grid 12) := box27686_25_gram236_run0Rows.map Grid.ofRows
private theorem box27686_25_gram236_run0_eq : (box27686_25_gram228_right.bind (run row27686Orientation.signs 11 0x9073974090738073974087a3a3414031507343717031)) = box27686_25_gram236_run0 := by decide +kernel

private theorem box27686_25_gram236_run : box27686_25_gram228_right.bind (run row27686Orientation.signs 11 0x9073974090738073974087a3a3414031507343717031) = box27686_25_gram236_run0 :=
  box27686_25_gram236_run0_eq

private def box27686_25_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram236_run0 0 0 1 10 (129203739988456) false).map Grid.toRows)
private def box27686_25_gram236_left : Option (Grid 12) := box27686_25_gram236_leftRows.map Grid.ofRows
private theorem box27686_25_gram236_left_eq : splitChild? row27686Orientation.signs box27686_25_gram236_run0 0 0 1 10 (129203739988456) false = box27686_25_gram236_left := by decide +kernel

private def box27686_25_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram236_run0 0 0 1 10 (129203739988456) true).map Grid.toRows)
private def box27686_25_gram236_right : Option (Grid 12) := box27686_25_gram236_rightRows.map Grid.ofRows
private theorem box27686_25_gram236_right_eq : splitChild? row27686Orientation.signs box27686_25_gram236_run0 0 0 1 10 (129203739988456) true = box27686_25_gram236_right := by decide +kernel

private def box27686_25_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram236_left.bind (run row27686Orientation.signs 14 0xa094a983a34198a0a490a940a983a0738073987087a3a471a051a341))).map Grid.toRows)
private def box27686_25_gram237_run0 : Option (Grid 12) := box27686_25_gram237_run0Rows.map Grid.ofRows
private theorem box27686_25_gram237_run0_eq : (box27686_25_gram236_left.bind (run row27686Orientation.signs 14 0xa094a983a34198a0a490a940a983a0738073987087a3a471a051a341)) = box27686_25_gram237_run0 := by decide +kernel

private theorem box27686_25_gram237_run : box27686_25_gram236_left.bind (run row27686Orientation.signs 14 0xa094a983a34198a0a490a940a983a0738073987087a3a471a051a341) = box27686_25_gram237_run0 :=
  box27686_25_gram237_run0_eq

def box27686_25_gram237 : Tree 12 := .close 14 0xa094a983a34198a0a490a940a983a0738073987087a3a471a051a341
private theorem box27686_25_gram237_checked : box27686_25_gram237.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram236_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram237_run (by decide +kernel)

private def box27686_25_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram236_right.bind (run row27686Orientation.signs 32 0x917397a171a991a4a194917497a3a9839173a341a49097a3a983a0739073a341a49097a3a9839873a073a34198a0a490984084a78493a98380739870a94087a38793a0738073a341987087a3a471a051a341))).map Grid.toRows)
private def box27686_25_gram238_run0 : Option (Grid 12) := box27686_25_gram238_run0Rows.map Grid.ofRows
private theorem box27686_25_gram238_run0_eq : (box27686_25_gram236_right.bind (run row27686Orientation.signs 32 0x917397a171a991a4a194917497a3a9839173a341a49097a3a983a0739073a341a49097a3a9839873a073a34198a0a490984084a78493a98380739870a94087a38793a0738073a341987087a3a471a051a341)) = box27686_25_gram238_run0 := by decide +kernel

private def box27686_25_gram238_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram238_run0.bind (run row27686Orientation.signs 9 0x917397a171a991a4a194917497a3a9839173))).map Grid.toRows)
private def box27686_25_gram238_run32 : Option (Grid 12) := box27686_25_gram238_run32Rows.map Grid.ofRows
private theorem box27686_25_gram238_run32_eq : (box27686_25_gram238_run0.bind (run row27686Orientation.signs 9 0x917397a171a991a4a194917497a3a9839173)) = box27686_25_gram238_run32 := by decide +kernel

private theorem box27686_25_gram238_run : box27686_25_gram236_right.bind (run row27686Orientation.signs 41 0x917397a171a991a4a194917497a3a9839173a341a49097a3a983a0739073a341a49097a3a9839873a073a34198a0a490984084a78493a98380739870a94087a38793a0738073a341987087a3a471a051a341) = box27686_25_gram238_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x917397a171a991a4a194917497a3a9839173a341a49097a3a983a0739073a341a49097a3a9839873a073a34198a0a490984084a78493a98380739870a94087a38793a0738073a341987087a3a471a051a341 box27686_25_gram238_run0_eq (box27686_25_gram238_run32_eq)

def box27686_25_gram238 : Tree 12 := .close 41 0x917397a171a991a4a194917497a3a9839173a341a49097a3a983a0739073a341a49097a3a9839873a073a34198a0a490984084a78493a98380739870a94087a38793a0738073a341987087a3a471a051a341
private theorem box27686_25_gram238_checked : box27686_25_gram238.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram236_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram238_run (by decide +kernel)

def box27686_25_gram236 : Tree 12 := .split 11 0x9073974090738073974087a3a3414031507343717031 1 10 (129203739988456) box27686_25_gram237 box27686_25_gram238
private theorem box27686_25_gram236_checked : box27686_25_gram236.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram228_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram236_run box27686_25_gram236_left_eq box27686_25_gram236_right_eq box27686_25_gram237_checked box27686_25_gram238_checked

def box27686_25_gram228 : Tree 12 := .split 2 0xa4719741 3 7 (7877775931097) box27686_25_gram229 box27686_25_gram236
private theorem box27686_25_gram228_checked : box27686_25_gram228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram220_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram228_run box27686_25_gram228_left_eq box27686_25_gram228_right_eq box27686_25_gram229_checked box27686_25_gram236_checked

def box27686_25_gram220 : Tree 12 := .split 4 0x437575a154a1a941 1 7 (-139550024769679) box27686_25_gram221 box27686_25_gram228
private theorem box27686_25_gram220_checked : box27686_25_gram220.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram219_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram220_run box27686_25_gram220_left_eq box27686_25_gram220_right_eq box27686_25_gram221_checked box27686_25_gram228_checked

private def box27686_25_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram219_right.bind (run row27686Orientation.signs 5 0x9541437575a154a1a941))).map Grid.toRows)
private def box27686_25_gram239_run0 : Option (Grid 12) := box27686_25_gram239_run0Rows.map Grid.ofRows
private theorem box27686_25_gram239_run0_eq : (box27686_25_gram219_right.bind (run row27686Orientation.signs 5 0x9541437575a154a1a941)) = box27686_25_gram239_run0 := by decide +kernel

private theorem box27686_25_gram239_run : box27686_25_gram219_right.bind (run row27686Orientation.signs 5 0x9541437575a154a1a941) = box27686_25_gram239_run0 :=
  box27686_25_gram239_run0_eq

private def box27686_25_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram239_run0 0 0 1 7 (-139550024769679) false).map Grid.toRows)
private def box27686_25_gram239_left : Option (Grid 12) := box27686_25_gram239_leftRows.map Grid.ofRows
private theorem box27686_25_gram239_left_eq : splitChild? row27686Orientation.signs box27686_25_gram239_run0 0 0 1 7 (-139550024769679) false = box27686_25_gram239_left := by decide +kernel

private def box27686_25_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram239_run0 0 0 1 7 (-139550024769679) true).map Grid.toRows)
private def box27686_25_gram239_right : Option (Grid 12) := box27686_25_gram239_rightRows.map Grid.ofRows
private theorem box27686_25_gram239_right_eq : splitChild? row27686Orientation.signs box27686_25_gram239_run0 0 0 1 7 (-139550024769679) true = box27686_25_gram239_right := by decide +kernel

private def box27686_25_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram239_left.bind (run row27686Orientation.signs 7 0x974087a3a34175a1a47197417031))).map Grid.toRows)
private def box27686_25_gram240_run0 : Option (Grid 12) := box27686_25_gram240_run0Rows.map Grid.ofRows
private theorem box27686_25_gram240_run0_eq : (box27686_25_gram239_left.bind (run row27686Orientation.signs 7 0x974087a3a34175a1a47197417031)) = box27686_25_gram240_run0 := by decide +kernel

private theorem box27686_25_gram240_run : box27686_25_gram239_left.bind (run row27686Orientation.signs 7 0x974087a3a34175a1a47197417031) = box27686_25_gram240_run0 :=
  box27686_25_gram240_run0_eq

private def box27686_25_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram240_run0 0 0 3 7 (7877775931097) false).map Grid.toRows)
private def box27686_25_gram240_left : Option (Grid 12) := box27686_25_gram240_leftRows.map Grid.ofRows
private theorem box27686_25_gram240_left_eq : splitChild? row27686Orientation.signs box27686_25_gram240_run0 0 0 3 7 (7877775931097) false = box27686_25_gram240_left := by decide +kernel

private def box27686_25_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram240_run0 0 0 3 7 (7877775931097) true).map Grid.toRows)
private def box27686_25_gram240_right : Option (Grid 12) := box27686_25_gram240_rightRows.map Grid.ofRows
private theorem box27686_25_gram240_right_eq : splitChild? row27686Orientation.signs box27686_25_gram240_run0 0 0 3 7 (7877775931097) true = box27686_25_gram240_right := by decide +kernel

private def box27686_25_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram240_left.bind (run row27686Orientation.signs 14 0x974087939173907340319870974087a3907380735073537143717031))).map Grid.toRows)
private def box27686_25_gram241_run0 : Option (Grid 12) := box27686_25_gram241_run0Rows.map Grid.ofRows
private theorem box27686_25_gram241_run0_eq : (box27686_25_gram240_left.bind (run row27686Orientation.signs 14 0x974087939173907340319870974087a3907380735073537143717031)) = box27686_25_gram241_run0 := by decide +kernel

private theorem box27686_25_gram241_run : box27686_25_gram240_left.bind (run row27686Orientation.signs 14 0x974087939173907340319870974087a3907380735073537143717031) = box27686_25_gram241_run0 :=
  box27686_25_gram241_run0_eq

private def box27686_25_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram241_run0 0 0 1 10 (151885685685651) false).map Grid.toRows)
private def box27686_25_gram241_left : Option (Grid 12) := box27686_25_gram241_leftRows.map Grid.ofRows
private theorem box27686_25_gram241_left_eq : splitChild? row27686Orientation.signs box27686_25_gram241_run0 0 0 1 10 (151885685685651) false = box27686_25_gram241_left := by decide +kernel

private def box27686_25_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram241_run0 0 0 1 10 (151885685685651) true).map Grid.toRows)
private def box27686_25_gram241_right : Option (Grid 12) := box27686_25_gram241_rightRows.map Grid.ofRows
private theorem box27686_25_gram241_right_eq : splitChild? row27686Orientation.signs box27686_25_gram241_run0 0 0 1 10 (151885685685651) true = box27686_25_gram241_right := by decide +kernel

private def box27686_25_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram241_left.bind (run row27686Orientation.signs 1 0xa051))).map Grid.toRows)
private def box27686_25_gram242_run0 : Option (Grid 12) := box27686_25_gram242_run0Rows.map Grid.ofRows
private theorem box27686_25_gram242_run0_eq : (box27686_25_gram241_left.bind (run row27686Orientation.signs 1 0xa051)) = box27686_25_gram242_run0 := by decide +kernel

private theorem box27686_25_gram242_run : box27686_25_gram241_left.bind (run row27686Orientation.signs 1 0xa051) = box27686_25_gram242_run0 :=
  box27686_25_gram242_run0_eq

private def box27686_25_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram242_run0 0 0 1 7 (-150393653584589) false).map Grid.toRows)
private def box27686_25_gram242_left : Option (Grid 12) := box27686_25_gram242_leftRows.map Grid.ofRows
private theorem box27686_25_gram242_left_eq : splitChild? row27686Orientation.signs box27686_25_gram242_run0 0 0 1 7 (-150393653584589) false = box27686_25_gram242_left := by decide +kernel

private def box27686_25_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram242_run0 0 0 1 7 (-150393653584589) true).map Grid.toRows)
private def box27686_25_gram242_right : Option (Grid 12) := box27686_25_gram242_rightRows.map Grid.ofRows
private theorem box27686_25_gram242_right_eq : splitChild? row27686Orientation.signs box27686_25_gram242_run0 0 0 1 7 (-150393653584589) true = box27686_25_gram242_right := by decide +kernel

private def box27686_25_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram242_left.bind (run row27686Orientation.signs 3 0x73a8a3757531))).map Grid.toRows)
private def box27686_25_gram243_run0 : Option (Grid 12) := box27686_25_gram243_run0Rows.map Grid.ofRows
private theorem box27686_25_gram243_run0_eq : (box27686_25_gram242_left.bind (run row27686Orientation.signs 3 0x73a8a3757531)) = box27686_25_gram243_run0 := by decide +kernel

private theorem box27686_25_gram243_run : box27686_25_gram242_left.bind (run row27686Orientation.signs 3 0x73a8a3757531) = box27686_25_gram243_run0 :=
  box27686_25_gram243_run0_eq

def box27686_25_gram243 : Tree 12 := .close 3 0x73a8a3757531
private theorem box27686_25_gram243_checked : box27686_25_gram243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram242_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram243_run (by decide +kernel)

private def box27686_25_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram242_right.bind (run row27686Orientation.signs 14 0xa094a9839873a341a49087a3a983a0739073a3414031a47143717031))).map Grid.toRows)
private def box27686_25_gram244_run0 : Option (Grid 12) := box27686_25_gram244_run0Rows.map Grid.ofRows
private theorem box27686_25_gram244_run0_eq : (box27686_25_gram242_right.bind (run row27686Orientation.signs 14 0xa094a9839873a341a49087a3a983a0739073a3414031a47143717031)) = box27686_25_gram244_run0 := by decide +kernel

private theorem box27686_25_gram244_run : box27686_25_gram242_right.bind (run row27686Orientation.signs 14 0xa094a9839873a341a49087a3a983a0739073a3414031a47143717031) = box27686_25_gram244_run0 :=
  box27686_25_gram244_run0_eq

def box27686_25_gram244 : Tree 12 := .close 14 0xa094a9839873a341a49087a3a983a0739073a3414031a47143717031
private theorem box27686_25_gram244_checked : box27686_25_gram244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram242_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram244_run (by decide +kernel)

def box27686_25_gram242 : Tree 12 := .split 1 0xa051 1 7 (-150393653584589) box27686_25_gram243 box27686_25_gram244
private theorem box27686_25_gram242_checked : box27686_25_gram242.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram241_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram242_run box27686_25_gram242_left_eq box27686_25_gram242_right_eq box27686_25_gram243_checked box27686_25_gram244_checked

private def box27686_25_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram241_right.bind (run row27686Orientation.signs 32 0x917497a39173a34197a0a490a9b898739073ba81b19891a587a3b19381939873a073a3514031a9409740b39891a5437587a398739573a0735371a3414031a940437587a375a154a1a471a351a051))).map Grid.toRows)
private def box27686_25_gram245_run0 : Option (Grid 12) := box27686_25_gram245_run0Rows.map Grid.ofRows
private theorem box27686_25_gram245_run0_eq : (box27686_25_gram241_right.bind (run row27686Orientation.signs 32 0x917497a39173a34197a0a490a9b898739073ba81b19891a587a3b19381939873a073a3514031a9409740b39891a5437587a398739573a0735371a3414031a940437587a375a154a1a471a351a051)) = box27686_25_gram245_run0 := by decide +kernel

private def box27686_25_gram245_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram245_run0.bind (run row27686Orientation.signs 7 0x917497a39173a34197a0a490a9b8))).map Grid.toRows)
private def box27686_25_gram245_run32 : Option (Grid 12) := box27686_25_gram245_run32Rows.map Grid.ofRows
private theorem box27686_25_gram245_run32_eq : (box27686_25_gram245_run0.bind (run row27686Orientation.signs 7 0x917497a39173a34197a0a490a9b8)) = box27686_25_gram245_run32 := by decide +kernel

private theorem box27686_25_gram245_run : box27686_25_gram241_right.bind (run row27686Orientation.signs 39 0x917497a39173a34197a0a490a9b898739073ba81b19891a587a3b19381939873a073a3514031a9409740b39891a5437587a398739573a0735371a3414031a940437587a375a154a1a471a351a051) = box27686_25_gram245_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x917497a39173a34197a0a490a9b898739073ba81b19891a587a3b19381939873a073a3514031a9409740b39891a5437587a398739573a0735371a3414031a940437587a375a154a1a471a351a051 box27686_25_gram245_run0_eq (box27686_25_gram245_run32_eq)

def box27686_25_gram245 : Tree 12 := .close 39 0x917497a39173a34197a0a490a9b898739073ba81b19891a587a3b19381939873a073a3514031a9409740b39891a5437587a398739573a0735371a3414031a940437587a375a154a1a471a351a051
private theorem box27686_25_gram245_checked : box27686_25_gram245.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram241_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram245_run (by decide +kernel)

def box27686_25_gram241 : Tree 12 := .split 14 0x974087939173907340319870974087a3907380735073537143717031 1 10 (151885685685651) box27686_25_gram242 box27686_25_gram245
private theorem box27686_25_gram241_checked : box27686_25_gram241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram240_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram241_run box27686_25_gram241_left_eq box27686_25_gram241_right_eq box27686_25_gram242_checked box27686_25_gram245_checked

private def box27686_25_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram240_right.bind (run row27686Orientation.signs 19 0xa175719497a375a3a9839173a34175319870a94071a5a375a073907380735371437175317031))).map Grid.toRows)
private def box27686_25_gram246_run0 : Option (Grid 12) := box27686_25_gram246_run0Rows.map Grid.ofRows
private theorem box27686_25_gram246_run0_eq : (box27686_25_gram240_right.bind (run row27686Orientation.signs 19 0xa175719497a375a3a9839173a34175319870a94071a5a375a073907380735371437175317031)) = box27686_25_gram246_run0 := by decide +kernel

private theorem box27686_25_gram246_run : box27686_25_gram240_right.bind (run row27686Orientation.signs 19 0xa175719497a375a3a9839173a34175319870a94071a5a375a073907380735371437175317031) = box27686_25_gram246_run0 :=
  box27686_25_gram246_run0_eq

def box27686_25_gram246 : Tree 12 := .close 19 0xa175719497a375a3a9839173a34175319870a94071a5a375a073907380735371437175317031
private theorem box27686_25_gram246_checked : box27686_25_gram246.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram240_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram246_run (by decide +kernel)

def box27686_25_gram240 : Tree 12 := .split 7 0x974087a3a34175a1a47197417031 3 7 (7877775931097) box27686_25_gram241 box27686_25_gram246
private theorem box27686_25_gram240_checked : box27686_25_gram240.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram239_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram240_run box27686_25_gram240_left_eq box27686_25_gram240_right_eq box27686_25_gram241_checked box27686_25_gram246_checked

private def box27686_25_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram239_right.bind (run row27686Orientation.signs 3 0xa341a4719741))).map Grid.toRows)
private def box27686_25_gram247_run0 : Option (Grid 12) := box27686_25_gram247_run0Rows.map Grid.ofRows
private theorem box27686_25_gram247_run0_eq : (box27686_25_gram239_right.bind (run row27686Orientation.signs 3 0xa341a4719741)) = box27686_25_gram247_run0 := by decide +kernel

private theorem box27686_25_gram247_run : box27686_25_gram239_right.bind (run row27686Orientation.signs 3 0xa341a4719741) = box27686_25_gram247_run0 :=
  box27686_25_gram247_run0_eq

private def box27686_25_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram247_run0 0 0 3 7 (7877775931097) false).map Grid.toRows)
private def box27686_25_gram247_left : Option (Grid 12) := box27686_25_gram247_leftRows.map Grid.ofRows
private theorem box27686_25_gram247_left_eq : splitChild? row27686Orientation.signs box27686_25_gram247_run0 0 0 3 7 (7877775931097) false = box27686_25_gram247_left := by decide +kernel

private def box27686_25_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram247_run0 0 0 3 7 (7877775931097) true).map Grid.toRows)
private def box27686_25_gram247_right : Option (Grid 12) := box27686_25_gram247_rightRows.map Grid.ofRows
private theorem box27686_25_gram247_right_eq : splitChild? row27686Orientation.signs box27686_25_gram247_run0 0 0 3 7 (7877775931097) true = box27686_25_gram247_right := by decide +kernel

private def box27686_25_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram247_left.bind (run row27686Orientation.signs 6 0x907397404031507343717031))).map Grid.toRows)
private def box27686_25_gram248_run0 : Option (Grid 12) := box27686_25_gram248_run0Rows.map Grid.ofRows
private theorem box27686_25_gram248_run0_eq : (box27686_25_gram247_left.bind (run row27686Orientation.signs 6 0x907397404031507343717031)) = box27686_25_gram248_run0 := by decide +kernel

private theorem box27686_25_gram248_run : box27686_25_gram247_left.bind (run row27686Orientation.signs 6 0x907397404031507343717031) = box27686_25_gram248_run0 :=
  box27686_25_gram248_run0_eq

private def box27686_25_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram248_run0 0 0 1 10 (151885685685651) false).map Grid.toRows)
private def box27686_25_gram248_left : Option (Grid 12) := box27686_25_gram248_leftRows.map Grid.ofRows
private theorem box27686_25_gram248_left_eq : splitChild? row27686Orientation.signs box27686_25_gram248_run0 0 0 1 10 (151885685685651) false = box27686_25_gram248_left := by decide +kernel

private def box27686_25_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram248_run0 0 0 1 10 (151885685685651) true).map Grid.toRows)
private def box27686_25_gram248_right : Option (Grid 12) := box27686_25_gram248_rightRows.map Grid.ofRows
private theorem box27686_25_gram248_right_eq : splitChild? row27686Orientation.signs box27686_25_gram248_run0 0 0 1 10 (151885685685651) true = box27686_25_gram248_right := by decide +kernel

private def box27686_25_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram248_left.bind (run row27686Orientation.signs 16 0x8793984084a78793984084a78793849398a38073a94087a3a341a041a471a051))).map Grid.toRows)
private def box27686_25_gram249_run0 : Option (Grid 12) := box27686_25_gram249_run0Rows.map Grid.ofRows
private theorem box27686_25_gram249_run0_eq : (box27686_25_gram248_left.bind (run row27686Orientation.signs 16 0x8793984084a78793984084a78793849398a38073a94087a3a341a041a471a051)) = box27686_25_gram249_run0 := by decide +kernel

private theorem box27686_25_gram249_run : box27686_25_gram248_left.bind (run row27686Orientation.signs 16 0x8793984084a78793984084a78793849398a38073a94087a3a341a041a471a051) = box27686_25_gram249_run0 :=
  box27686_25_gram249_run0_eq

private def box27686_25_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram249_run0 0 0 1 7 (-128706395954769) false).map Grid.toRows)
private def box27686_25_gram249_left : Option (Grid 12) := box27686_25_gram249_leftRows.map Grid.ofRows
private theorem box27686_25_gram249_left_eq : splitChild? row27686Orientation.signs box27686_25_gram249_run0 0 0 1 7 (-128706395954769) false = box27686_25_gram249_left := by decide +kernel

private def box27686_25_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram249_run0 0 0 1 7 (-128706395954769) true).map Grid.toRows)
private def box27686_25_gram249_right : Option (Grid 12) := box27686_25_gram249_rightRows.map Grid.ofRows
private theorem box27686_25_gram249_right_eq : splitChild? row27686Orientation.signs box27686_25_gram249_run0 0 0 1 7 (-128706395954769) true = box27686_25_gram249_right := by decide +kernel

private def box27686_25_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram249_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9b7a8b59885a48793ba83b7839873b57395738573a9409740b3a9b398b79487a387938493a983b78398735273907354715371a341a04140313270a94098409740a0739073807375a1a471847143717031))).map Grid.toRows)
private def box27686_25_gram250_run0 : Option (Grid 12) := box27686_25_gram250_run0Rows.map Grid.ofRows
private theorem box27686_25_gram250_run0_eq : (box27686_25_gram249_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9b7a8b59885a48793ba83b7839873b57395738573a9409740b3a9b398b79487a387938493a983b78398735273907354715371a341a04140313270a94098409740a0739073807375a1a471847143717031)) = box27686_25_gram250_run0 := by decide +kernel

private def box27686_25_gram250_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram250_run0.bind (run row27686Orientation.signs 14 0x52b6b265b573b273b753b3a9b7a8b59885a48793ba83b7839873b573))).map Grid.toRows)
private def box27686_25_gram250_run32 : Option (Grid 12) := box27686_25_gram250_run32Rows.map Grid.ofRows
private theorem box27686_25_gram250_run32_eq : (box27686_25_gram250_run0.bind (run row27686Orientation.signs 14 0x52b6b265b573b273b753b3a9b7a8b59885a48793ba83b7839873b573)) = box27686_25_gram250_run32 := by decide +kernel

private theorem box27686_25_gram250_run : box27686_25_gram249_left.bind (run row27686Orientation.signs 46 0x52b6b265b573b273b753b3a9b7a8b59885a48793ba83b7839873b57395738573a9409740b3a9b398b79487a387938493a983b78398735273907354715371a341a04140313270a94098409740a0739073807375a1a471847143717031) = box27686_25_gram250_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x52b6b265b573b273b753b3a9b7a8b59885a48793ba83b7839873b57395738573a9409740b3a9b398b79487a387938493a983b78398735273907354715371a341a04140313270a94098409740a0739073807375a1a471847143717031 box27686_25_gram250_run0_eq (box27686_25_gram250_run32_eq)

def box27686_25_gram250 : Tree 12 := .close 46 0x52b6b265b573b273b753b3a9b7a8b59885a48793ba83b7839873b57395738573a9409740b3a9b398b79487a387938493a983b78398735273907354715371a341a04140313270a94098409740a0739073807375a1a471847143717031
private theorem box27686_25_gram250_checked : box27686_25_gram250.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram249_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram250_run (by decide +kernel)

private def box27686_25_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram249_right.bind (run row27686Orientation.signs 32 0xa15252b6b573b273b732b3a9a9b8b265b7a3ba73b573b7a8ba83b783b3a9b39887939873a94097409073a0515031974087a3a9839873a27352735371a34140313270217098409740849375a1a471847143717031))).map Grid.toRows)
private def box27686_25_gram251_run0 : Option (Grid 12) := box27686_25_gram251_run0Rows.map Grid.ofRows
private theorem box27686_25_gram251_run0_eq : (box27686_25_gram249_right.bind (run row27686Orientation.signs 32 0xa15252b6b573b273b732b3a9a9b8b265b7a3ba73b573b7a8ba83b783b3a9b39887939873a94097409073a0515031974087a3a9839873a27352735371a34140313270217098409740849375a1a471847143717031)) = box27686_25_gram251_run0 := by decide +kernel

private def box27686_25_gram251_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram251_run0.bind (run row27686Orientation.signs 10 0xa15252b6b573b273b732b3a9a9b8b265b7a3ba73))).map Grid.toRows)
private def box27686_25_gram251_run32 : Option (Grid 12) := box27686_25_gram251_run32Rows.map Grid.ofRows
private theorem box27686_25_gram251_run32_eq : (box27686_25_gram251_run0.bind (run row27686Orientation.signs 10 0xa15252b6b573b273b732b3a9a9b8b265b7a3ba73)) = box27686_25_gram251_run32 := by decide +kernel

private theorem box27686_25_gram251_run : box27686_25_gram249_right.bind (run row27686Orientation.signs 42 0xa15252b6b573b273b732b3a9a9b8b265b7a3ba73b573b7a8ba83b783b3a9b39887939873a94097409073a0515031974087a3a9839873a27352735371a34140313270217098409740849375a1a471847143717031) = box27686_25_gram251_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xa15252b6b573b273b732b3a9a9b8b265b7a3ba73b573b7a8ba83b783b3a9b39887939873a94097409073a0515031974087a3a9839873a27352735371a34140313270217098409740849375a1a471847143717031 box27686_25_gram251_run0_eq (box27686_25_gram251_run32_eq)

def box27686_25_gram251 : Tree 12 := .close 42 0xa15252b6b573b273b732b3a9a9b8b265b7a3ba73b573b7a8ba83b783b3a9b39887939873a94097409073a0515031974087a3a9839873a27352735371a34140313270217098409740849375a1a471847143717031
private theorem box27686_25_gram251_checked : box27686_25_gram251.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram249_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram251_run (by decide +kernel)

def box27686_25_gram249 : Tree 12 := .split 16 0x8793984084a78793984084a78793849398a38073a94087a3a341a041a471a051 1 7 (-128706395954769) box27686_25_gram250 box27686_25_gram251
private theorem box27686_25_gram249_checked : box27686_25_gram249.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram248_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram249_run box27686_25_gram249_left_eq box27686_25_gram249_right_eq box27686_25_gram250_checked box27686_25_gram251_checked

private def box27686_25_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram248_right.bind (run row27686Orientation.signs 12 0x98408073847184a78793849398a387a3a341a940a471a051))).map Grid.toRows)
private def box27686_25_gram252_run0 : Option (Grid 12) := box27686_25_gram252_run0Rows.map Grid.ofRows
private theorem box27686_25_gram252_run0_eq : (box27686_25_gram248_right.bind (run row27686Orientation.signs 12 0x98408073847184a78793849398a387a3a341a940a471a051)) = box27686_25_gram252_run0 := by decide +kernel

private theorem box27686_25_gram252_run : box27686_25_gram248_right.bind (run row27686Orientation.signs 12 0x98408073847184a78793849398a387a3a341a940a471a051) = box27686_25_gram252_run0 :=
  box27686_25_gram252_run0_eq

private def box27686_25_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram252_run0 0 0 1 7 (-128706395954769) false).map Grid.toRows)
private def box27686_25_gram252_left : Option (Grid 12) := box27686_25_gram252_leftRows.map Grid.ofRows
private theorem box27686_25_gram252_left_eq : splitChild? row27686Orientation.signs box27686_25_gram252_run0 0 0 1 7 (-128706395954769) false = box27686_25_gram252_left := by decide +kernel

private def box27686_25_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram252_run0 0 0 1 7 (-128706395954769) true).map Grid.toRows)
private def box27686_25_gram252_right : Option (Grid 12) := box27686_25_gram252_rightRows.map Grid.ofRows
private theorem box27686_25_gram252_right_eq : splitChild? row27686Orientation.signs box27686_25_gram252_run0 0 0 1 7 (-128706395954769) true = box27686_25_gram252_right := by decide +kernel

private def box27686_25_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram252_left.bind (run row27686Orientation.signs 32 0xb793b753b3a9a9b8b7a8b375b783b573ba81b3a9b7a8b398b1988793b1938193ba839873a9409740b398a983987391739073a341a0414031974075a1a47143717031))).map Grid.toRows)
private def box27686_25_gram253_run0 : Option (Grid 12) := box27686_25_gram253_run0Rows.map Grid.ofRows
private theorem box27686_25_gram253_run0_eq : (box27686_25_gram252_left.bind (run row27686Orientation.signs 32 0xb793b753b3a9a9b8b7a8b375b783b573ba81b3a9b7a8b398b1988793b1938193ba839873a9409740b398a983987391739073a341a0414031974075a1a47143717031)) = box27686_25_gram253_run0 := by decide +kernel

private def box27686_25_gram253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram253_run0.bind (run row27686Orientation.signs 1 0xb793))).map Grid.toRows)
private def box27686_25_gram253_run32 : Option (Grid 12) := box27686_25_gram253_run32Rows.map Grid.ofRows
private theorem box27686_25_gram253_run32_eq : (box27686_25_gram253_run0.bind (run row27686Orientation.signs 1 0xb793)) = box27686_25_gram253_run32 := by decide +kernel

private theorem box27686_25_gram253_run : box27686_25_gram252_left.bind (run row27686Orientation.signs 33 0xb793b753b3a9a9b8b7a8b375b783b573ba81b3a9b7a8b398b1988793b1938193ba839873a9409740b398a983987391739073a341a0414031974075a1a47143717031) = box27686_25_gram253_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xb793b753b3a9a9b8b7a8b375b783b573ba81b3a9b7a8b398b1988793b1938193ba839873a9409740b398a983987391739073a341a0414031974075a1a47143717031 box27686_25_gram253_run0_eq (box27686_25_gram253_run32_eq)

def box27686_25_gram253 : Tree 12 := .close 33 0xb793b753b3a9a9b8b7a8b375b783b573ba81b3a9b7a8b398b1988793b1938193ba839873a9409740b398a983987391739073a341a0414031974075a1a47143717031
private theorem box27686_25_gram253_checked : box27686_25_gram253.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram252_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram253_run (by decide +kernel)

private def box27686_25_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram252_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a887939873ba81a9409740b198b193917381739073b39887939873974087a352735371a341a0414031327075a1a47143717031))).map Grid.toRows)
private def box27686_25_gram254_run0 : Option (Grid 12) := box27686_25_gram254_run0Rows.map Grid.ofRows
private theorem box27686_25_gram254_run0_eq : (box27686_25_gram252_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a887939873ba81a9409740b198b193917381739073b39887939873974087a352735371a341a0414031327075a1a47143717031)) = box27686_25_gram254_run0 := by decide +kernel

private def box27686_25_gram254_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram254_run0.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_25_gram254_run32 : Option (Grid 12) := box27686_25_gram254_run32Rows.map Grid.ofRows
private theorem box27686_25_gram254_run32_eq : (box27686_25_gram254_run0.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_25_gram254_run32 := by decide +kernel

private theorem box27686_25_gram254_run : box27686_25_gram252_right.bind (run row27686Orientation.signs 33 0x52b6b265b573b273b781b3a9a9b8b7a887939873ba81a9409740b198b193917381739073b39887939873974087a352735371a341a0414031327075a1a47143717031) = box27686_25_gram254_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x52b6b265b573b273b781b3a9a9b8b7a887939873ba81a9409740b198b193917381739073b39887939873974087a352735371a341a0414031327075a1a47143717031 box27686_25_gram254_run0_eq (box27686_25_gram254_run32_eq)

def box27686_25_gram254 : Tree 12 := .close 33 0x52b6b265b573b273b781b3a9a9b8b7a887939873ba81a9409740b198b193917381739073b39887939873974087a352735371a341a0414031327075a1a47143717031
private theorem box27686_25_gram254_checked : box27686_25_gram254.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram252_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram254_run (by decide +kernel)

def box27686_25_gram252 : Tree 12 := .split 12 0x98408073847184a78793849398a387a3a341a940a471a051 1 7 (-128706395954769) box27686_25_gram253 box27686_25_gram254
private theorem box27686_25_gram252_checked : box27686_25_gram252.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram248_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram252_run box27686_25_gram252_left_eq box27686_25_gram252_right_eq box27686_25_gram253_checked box27686_25_gram254_checked

def box27686_25_gram248 : Tree 12 := .split 6 0x907397404031507343717031 1 10 (151885685685651) box27686_25_gram249 box27686_25_gram252
private theorem box27686_25_gram248_checked : box27686_25_gram248.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram247_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram248_run box27686_25_gram248_left_eq box27686_25_gram248_right_eq box27686_25_gram249_checked box27686_25_gram252_checked

private def box27686_25_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram247_right.bind (run row27686Orientation.signs 32 0x98408793849380738471984084a7879384939840974084a78793849390739840974084a787938493907380739870974087a390738073a3414031974087a3507343717031))).map Grid.toRows)
private def box27686_25_gram255_run0 : Option (Grid 12) := box27686_25_gram255_run0Rows.map Grid.ofRows
private theorem box27686_25_gram255_run0_eq : (box27686_25_gram247_right.bind (run row27686Orientation.signs 32 0x98408793849380738471984084a7879384939840974084a78793849390739840974084a787938493907380739870974087a390738073a3414031974087a3507343717031)) = box27686_25_gram255_run0 := by decide +kernel

private def box27686_25_gram255_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram255_run0.bind (run row27686Orientation.signs 2 0x98408793))).map Grid.toRows)
private def box27686_25_gram255_run32 : Option (Grid 12) := box27686_25_gram255_run32Rows.map Grid.ofRows
private theorem box27686_25_gram255_run32_eq : (box27686_25_gram255_run0.bind (run row27686Orientation.signs 2 0x98408793)) = box27686_25_gram255_run32 := by decide +kernel

private theorem box27686_25_gram255_run : box27686_25_gram247_right.bind (run row27686Orientation.signs 34 0x98408793849380738471984084a7879384939840974084a78793849390739840974084a787938493907380739870974087a390738073a3414031974087a3507343717031) = box27686_25_gram255_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x98408793849380738471984084a7879384939840974084a78793849390739840974084a787938493907380739870974087a390738073a3414031974087a3507343717031 box27686_25_gram255_run0_eq (box27686_25_gram255_run32_eq)

private def box27686_25_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram255_run32 0 0 1 10 (151885685685651) false).map Grid.toRows)
private def box27686_25_gram255_left : Option (Grid 12) := box27686_25_gram255_leftRows.map Grid.ofRows
private theorem box27686_25_gram255_left_eq : splitChild? row27686Orientation.signs box27686_25_gram255_run32 0 0 1 10 (151885685685651) false = box27686_25_gram255_left := by decide +kernel

private def box27686_25_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram255_run32 0 0 1 10 (151885685685651) true).map Grid.toRows)
private def box27686_25_gram255_right : Option (Grid 12) := box27686_25_gram255_rightRows.map Grid.ofRows
private theorem box27686_25_gram255_right_eq : splitChild? row27686Orientation.signs box27686_25_gram255_run32 0 0 1 10 (151885685685651) true = box27686_25_gram255_right := by decide +kernel

private def box27686_25_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram255_left.bind (run row27686Orientation.signs 4 0x87a3a341a471a051))).map Grid.toRows)
private def box27686_25_gram256_run0 : Option (Grid 12) := box27686_25_gram256_run0Rows.map Grid.ofRows
private theorem box27686_25_gram256_run0_eq : (box27686_25_gram255_left.bind (run row27686Orientation.signs 4 0x87a3a341a471a051)) = box27686_25_gram256_run0 := by decide +kernel

private theorem box27686_25_gram256_run : box27686_25_gram255_left.bind (run row27686Orientation.signs 4 0x87a3a341a471a051) = box27686_25_gram256_run0 :=
  box27686_25_gram256_run0_eq

private def box27686_25_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram256_run0 0 0 1 7 (-128706395954769) false).map Grid.toRows)
private def box27686_25_gram256_left : Option (Grid 12) := box27686_25_gram256_leftRows.map Grid.ofRows
private theorem box27686_25_gram256_left_eq : splitChild? row27686Orientation.signs box27686_25_gram256_run0 0 0 1 7 (-128706395954769) false = box27686_25_gram256_left := by decide +kernel

private def box27686_25_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram256_run0 0 0 1 7 (-128706395954769) true).map Grid.toRows)
private def box27686_25_gram256_right : Option (Grid 12) := box27686_25_gram256_rightRows.map Grid.ofRows
private theorem box27686_25_gram256_right_eq : splitChild? row27686Orientation.signs box27686_25_gram256_run0 0 0 1 7 (-128706395954769) true = box27686_25_gram256_right := by decide +kernel

private def box27686_25_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram256_left.bind (run row27686Orientation.signs 13 0xa983a341a490a940a983a0739073a34140319740a47143717031))).map Grid.toRows)
private def box27686_25_gram257_run0 : Option (Grid 12) := box27686_25_gram257_run0Rows.map Grid.ofRows
private theorem box27686_25_gram257_run0_eq : (box27686_25_gram256_left.bind (run row27686Orientation.signs 13 0xa983a341a490a940a983a0739073a34140319740a47143717031)) = box27686_25_gram257_run0 := by decide +kernel

private theorem box27686_25_gram257_run : box27686_25_gram256_left.bind (run row27686Orientation.signs 13 0xa983a341a490a940a983a0739073a34140319740a47143717031) = box27686_25_gram257_run0 :=
  box27686_25_gram257_run0_eq

def box27686_25_gram257 : Tree 12 := .close 13 0xa983a341a490a940a983a0739073a34140319740a47143717031
private theorem box27686_25_gram257_checked : box27686_25_gram257.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram256_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram257_run (by decide +kernel)

private def box27686_25_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram256_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b753b3a9b7a887a38793ba83a341a490a9409740b3a9b398a9839873527390735371a341a04140313270a9409740a073907375a1a47143717031))).map Grid.toRows)
private def box27686_25_gram258_run0 : Option (Grid 12) := box27686_25_gram258_run0Rows.map Grid.ofRows
private theorem box27686_25_gram258_run0_eq : (box27686_25_gram256_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b753b3a9b7a887a38793ba83a341a490a9409740b3a9b398a9839873527390735371a341a04140313270a9409740a073907375a1a47143717031)) = box27686_25_gram258_run0 := by decide +kernel

private theorem box27686_25_gram258_run : box27686_25_gram256_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b753b3a9b7a887a38793ba83a341a490a9409740b3a9b398a9839873527390735371a341a04140313270a9409740a073907375a1a47143717031) = box27686_25_gram258_run0 :=
  box27686_25_gram258_run0_eq

def box27686_25_gram258 : Tree 12 := .close 32 0x52b6b573b273b753b3a9b7a887a38793ba83a341a490a9409740b3a9b398a9839873527390735371a341a04140313270a9409740a073907375a1a47143717031
private theorem box27686_25_gram258_checked : box27686_25_gram258.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram256_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram258_run (by decide +kernel)

def box27686_25_gram256 : Tree 12 := .split 4 0x87a3a341a471a051 1 7 (-128706395954769) box27686_25_gram257 box27686_25_gram258
private theorem box27686_25_gram256_checked : box27686_25_gram256.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram255_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram256_run box27686_25_gram256_left_eq box27686_25_gram256_right_eq box27686_25_gram257_checked box27686_25_gram258_checked

private def box27686_25_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram255_right.bind (run row27686Orientation.signs 5 0xa34187a3a471a051a341))).map Grid.toRows)
private def box27686_25_gram259_run0 : Option (Grid 12) := box27686_25_gram259_run0Rows.map Grid.ofRows
private theorem box27686_25_gram259_run0_eq : (box27686_25_gram255_right.bind (run row27686Orientation.signs 5 0xa34187a3a471a051a341)) = box27686_25_gram259_run0 := by decide +kernel

private theorem box27686_25_gram259_run : box27686_25_gram255_right.bind (run row27686Orientation.signs 5 0xa34187a3a471a051a341) = box27686_25_gram259_run0 :=
  box27686_25_gram259_run0_eq

private def box27686_25_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram259_run0 0 0 1 7 (-128706395954769) false).map Grid.toRows)
private def box27686_25_gram259_left : Option (Grid 12) := box27686_25_gram259_leftRows.map Grid.ofRows
private theorem box27686_25_gram259_left_eq : splitChild? row27686Orientation.signs box27686_25_gram259_run0 0 0 1 7 (-128706395954769) false = box27686_25_gram259_left := by decide +kernel

private def box27686_25_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram259_run0 0 0 1 7 (-128706395954769) true).map Grid.toRows)
private def box27686_25_gram259_right : Option (Grid 12) := box27686_25_gram259_rightRows.map Grid.ofRows
private theorem box27686_25_gram259_right_eq : splitChild? row27686Orientation.signs box27686_25_gram259_run0 0 0 1 7 (-128706395954769) true = box27686_25_gram259_right := by decide +kernel

private def box27686_25_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram259_left.bind (run row27686Orientation.signs 32 0xb783b753875385b9b3a995b8b7a8b59885a78793ba83a9839873b573957385735371a9409740b3a9b398a37587a375a38793a983b783987390735371a3414031a9409740a073907375a1a471437175317031))).map Grid.toRows)
private def box27686_25_gram260_run0 : Option (Grid 12) := box27686_25_gram260_run0Rows.map Grid.ofRows
private theorem box27686_25_gram260_run0_eq : (box27686_25_gram259_left.bind (run row27686Orientation.signs 32 0xb783b753875385b9b3a995b8b7a8b59885a78793ba83a9839873b573957385735371a9409740b3a9b398a37587a375a38793a983b783987390735371a3414031a9409740a073907375a1a471437175317031)) = box27686_25_gram260_run0 := by decide +kernel

private def box27686_25_gram260_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram260_run0.bind (run row27686Orientation.signs 9 0xb783b753875385b9b3a995b8b7a8b59885a7))).map Grid.toRows)
private def box27686_25_gram260_run32 : Option (Grid 12) := box27686_25_gram260_run32Rows.map Grid.ofRows
private theorem box27686_25_gram260_run32_eq : (box27686_25_gram260_run0.bind (run row27686Orientation.signs 9 0xb783b753875385b9b3a995b8b7a8b59885a7)) = box27686_25_gram260_run32 := by decide +kernel

private theorem box27686_25_gram260_run : box27686_25_gram259_left.bind (run row27686Orientation.signs 41 0xb783b753875385b9b3a995b8b7a8b59885a78793ba83a9839873b573957385735371a9409740b3a9b398a37587a375a38793a983b783987390735371a3414031a9409740a073907375a1a471437175317031) = box27686_25_gram260_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xb783b753875385b9b3a995b8b7a8b59885a78793ba83a9839873b573957385735371a9409740b3a9b398a37587a375a38793a983b783987390735371a3414031a9409740a073907375a1a471437175317031 box27686_25_gram260_run0_eq (box27686_25_gram260_run32_eq)

def box27686_25_gram260 : Tree 12 := .close 41 0xb783b753875385b9b3a995b8b7a8b59885a78793ba83a9839873b573957385735371a9409740b3a9b398a37587a375a38793a983b783987390735371a3414031a9409740a073907375a1a471437175317031
private theorem box27686_25_gram260_checked : box27686_25_gram260.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram259_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram260_run (by decide +kernel)

private def box27686_25_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram259_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b78132a0b3a9a9b8b7a8ba81b1988793b193b39881939873a2739173a9409740914087a39073a341a0414031327075a1a47143717031))).map Grid.toRows)
private def box27686_25_gram261_run0 : Option (Grid 12) := box27686_25_gram261_run0Rows.map Grid.ofRows
private theorem box27686_25_gram261_run0_eq : (box27686_25_gram259_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b78132a0b3a9a9b8b7a8ba81b1988793b193b39881939873a2739173a9409740914087a39073a341a0414031327075a1a47143717031)) = box27686_25_gram261_run0 := by decide +kernel

private theorem box27686_25_gram261_run : box27686_25_gram259_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b78132a0b3a9a9b8b7a8ba81b1988793b193b39881939873a2739173a9409740914087a39073a341a0414031327075a1a47143717031) = box27686_25_gram261_run0 :=
  box27686_25_gram261_run0_eq

def box27686_25_gram261 : Tree 12 := .close 32 0x52b6b265b573b2735273b78132a0b3a9a9b8b7a8ba81b1988793b193b39881939873a2739173a9409740914087a39073a341a0414031327075a1a47143717031
private theorem box27686_25_gram261_checked : box27686_25_gram261.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram259_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram261_run (by decide +kernel)

def box27686_25_gram259 : Tree 12 := .split 5 0xa34187a3a471a051a341 1 7 (-128706395954769) box27686_25_gram260 box27686_25_gram261
private theorem box27686_25_gram259_checked : box27686_25_gram259.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram255_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram259_run box27686_25_gram259_left_eq box27686_25_gram259_right_eq box27686_25_gram260_checked box27686_25_gram261_checked

def box27686_25_gram255 : Tree 12 := .split 34 0x98408793849380738471984084a7879384939840974084a78793849390739840974084a787938493907380739870974087a390738073a3414031974087a3507343717031 1 10 (151885685685651) box27686_25_gram256 box27686_25_gram259
private theorem box27686_25_gram255_checked : box27686_25_gram255.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram247_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram255_run box27686_25_gram255_left_eq box27686_25_gram255_right_eq box27686_25_gram256_checked box27686_25_gram259_checked

def box27686_25_gram247 : Tree 12 := .split 3 0xa341a4719741 3 7 (7877775931097) box27686_25_gram248 box27686_25_gram255
private theorem box27686_25_gram247_checked : box27686_25_gram247.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram239_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram247_run box27686_25_gram247_left_eq box27686_25_gram247_right_eq box27686_25_gram248_checked box27686_25_gram255_checked

def box27686_25_gram239 : Tree 12 := .split 5 0x9541437575a154a1a941 1 7 (-139550024769679) box27686_25_gram240 box27686_25_gram247
private theorem box27686_25_gram239_checked : box27686_25_gram239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram219_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram239_run box27686_25_gram239_left_eq box27686_25_gram239_right_eq box27686_25_gram240_checked box27686_25_gram247_checked

def box27686_25_gram219 : Tree 12 := .split 1 0x9173 1 10 (140544712837054) box27686_25_gram220 box27686_25_gram239
theorem box27686_25_gram219_checked : box27686_25_gram219.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram167_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram219_run box27686_25_gram219_left_eq box27686_25_gram219_right_eq box27686_25_gram220_checked box27686_25_gram239_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
