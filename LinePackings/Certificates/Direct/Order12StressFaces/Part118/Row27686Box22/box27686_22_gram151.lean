module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_22_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram150_left.bind (run row27686Orientation.signs 5 0xa341437575a154a1a941))).map Grid.toRows)
private def box27686_22_gram151_run0 : Option (Grid 12) := box27686_22_gram151_run0Rows.map Grid.ofRows
private theorem box27686_22_gram151_run0_eq : (box27686_22_gram150_left.bind (run row27686Orientation.signs 5 0xa341437575a154a1a941)) = box27686_22_gram151_run0 := by decide +kernel

private theorem box27686_22_gram151_run : box27686_22_gram150_left.bind (run row27686Orientation.signs 5 0xa341437575a154a1a941) = box27686_22_gram151_run0 :=
  box27686_22_gram151_run0_eq

private def box27686_22_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram151_run0 0 0 1 7 (-139549281893457) false).map Grid.toRows)
private def box27686_22_gram151_left : Option (Grid 12) := box27686_22_gram151_leftRows.map Grid.ofRows
private theorem box27686_22_gram151_left_eq : splitChild? row27686Orientation.signs box27686_22_gram151_run0 0 0 1 7 (-139549281893457) false = box27686_22_gram151_left := by decide +kernel

private def box27686_22_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram151_run0 0 0 1 7 (-139549281893457) true).map Grid.toRows)
private def box27686_22_gram151_right : Option (Grid 12) := box27686_22_gram151_rightRows.map Grid.ofRows
private theorem box27686_22_gram151_right_eq : splitChild? row27686Orientation.signs box27686_22_gram151_run0 0 0 1 7 (-139549281893457) true = box27686_22_gram151_right := by decide +kernel

private def box27686_22_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram151_left.bind (run row27686Orientation.signs 8 0x974080a3a0414031a471437197417031))).map Grid.toRows)
private def box27686_22_gram152_run0 : Option (Grid 12) := box27686_22_gram152_run0Rows.map Grid.ofRows
private theorem box27686_22_gram152_run0_eq : (box27686_22_gram151_left.bind (run row27686Orientation.signs 8 0x974080a3a0414031a471437197417031)) = box27686_22_gram152_run0 := by decide +kernel

private theorem box27686_22_gram152_run : box27686_22_gram151_left.bind (run row27686Orientation.signs 8 0x974080a3a0414031a471437197417031) = box27686_22_gram152_run0 :=
  box27686_22_gram152_run0_eq

private def box27686_22_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram152_run0 0 0 3 7 (-17129694464417) false).map Grid.toRows)
private def box27686_22_gram152_left : Option (Grid 12) := box27686_22_gram152_leftRows.map Grid.ofRows
private theorem box27686_22_gram152_left_eq : splitChild? row27686Orientation.signs box27686_22_gram152_run0 0 0 3 7 (-17129694464417) false = box27686_22_gram152_left := by decide +kernel

private def box27686_22_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram152_run0 0 0 3 7 (-17129694464417) true).map Grid.toRows)
private def box27686_22_gram152_right : Option (Grid 12) := box27686_22_gram152_rightRows.map Grid.ofRows
private theorem box27686_22_gram152_right_eq : splitChild? row27686Orientation.signs box27686_22_gram152_run0 0 0 3 7 (-17129694464417) true = box27686_22_gram152_right := by decide +kernel

private def box27686_22_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram152_left.bind (run row27686Orientation.signs 6 0x9870974087a3907350737031))).map Grid.toRows)
private def box27686_22_gram153_run0 : Option (Grid 12) := box27686_22_gram153_run0Rows.map Grid.ofRows
private theorem box27686_22_gram153_run0_eq : (box27686_22_gram152_left.bind (run row27686Orientation.signs 6 0x9870974087a3907350737031)) = box27686_22_gram153_run0 := by decide +kernel

private theorem box27686_22_gram153_run : box27686_22_gram152_left.bind (run row27686Orientation.signs 6 0x9870974087a3907350737031) = box27686_22_gram153_run0 :=
  box27686_22_gram153_run0_eq

private def box27686_22_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram153_run0 0 0 1 10 (128174959840615) false).map Grid.toRows)
private def box27686_22_gram153_left : Option (Grid 12) := box27686_22_gram153_leftRows.map Grid.ofRows
private theorem box27686_22_gram153_left_eq : splitChild? row27686Orientation.signs box27686_22_gram153_run0 0 0 1 10 (128174959840615) false = box27686_22_gram153_left := by decide +kernel

private def box27686_22_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram153_run0 0 0 1 10 (128174959840615) true).map Grid.toRows)
private def box27686_22_gram153_right : Option (Grid 12) := box27686_22_gram153_rightRows.map Grid.ofRows
private theorem box27686_22_gram153_right_eq : splitChild? row27686Orientation.signs box27686_22_gram153_run0 0 0 1 10 (128174959840615) true = box27686_22_gram153_right := by decide +kernel

private def box27686_22_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram153_left.bind (run row27686Orientation.signs 12 0xa094a983a341a041a490987087a380a3a983a471a051a341))).map Grid.toRows)
private def box27686_22_gram154_run0 : Option (Grid 12) := box27686_22_gram154_run0Rows.map Grid.ofRows
private theorem box27686_22_gram154_run0_eq : (box27686_22_gram153_left.bind (run row27686Orientation.signs 12 0xa094a983a341a041a490987087a380a3a983a471a051a341)) = box27686_22_gram154_run0 := by decide +kernel

private theorem box27686_22_gram154_run : box27686_22_gram153_left.bind (run row27686Orientation.signs 12 0xa094a983a341a041a490987087a380a3a983a471a051a341) = box27686_22_gram154_run0 :=
  box27686_22_gram154_run0_eq

def box27686_22_gram154 : Tree 12 := .close 12 0xa094a983a341a041a490987087a380a3a983a471a051a341
private theorem box27686_22_gram154_checked : box27686_22_gram154.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram153_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram154_run (by decide +kernel)

private def box27686_22_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram153_right.bind (run row27686Orientation.signs 15 0x73a88793a341a490987087a380a38793a983a341987080a3a471a051a041))).map Grid.toRows)
private def box27686_22_gram155_run0 : Option (Grid 12) := box27686_22_gram155_run0Rows.map Grid.ofRows
private theorem box27686_22_gram155_run0_eq : (box27686_22_gram153_right.bind (run row27686Orientation.signs 15 0x73a88793a341a490987087a380a38793a983a341987080a3a471a051a041)) = box27686_22_gram155_run0 := by decide +kernel

private theorem box27686_22_gram155_run : box27686_22_gram153_right.bind (run row27686Orientation.signs 15 0x73a88793a341a490987087a380a38793a983a341987080a3a471a051a041) = box27686_22_gram155_run0 :=
  box27686_22_gram155_run0_eq

def box27686_22_gram155 : Tree 12 := .close 15 0x73a88793a341a490987087a380a38793a983a341987080a3a471a051a041
private theorem box27686_22_gram155_checked : box27686_22_gram155.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram153_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram155_run (by decide +kernel)

def box27686_22_gram153 : Tree 12 := .split 6 0x9870974087a3907350737031 1 10 (128174959840615) box27686_22_gram154 box27686_22_gram155
private theorem box27686_22_gram153_checked : box27686_22_gram153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram152_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram153_run box27686_22_gram153_left_eq box27686_22_gram153_right_eq box27686_22_gram154_checked box27686_22_gram155_checked

private def box27686_22_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram152_right.bind (run row27686Orientation.signs 9 0x8091987091739073974087a3907350737031))).map Grid.toRows)
private def box27686_22_gram156_run0 : Option (Grid 12) := box27686_22_gram156_run0Rows.map Grid.ofRows
private theorem box27686_22_gram156_run0_eq : (box27686_22_gram152_right.bind (run row27686Orientation.signs 9 0x8091987091739073974087a3907350737031)) = box27686_22_gram156_run0 := by decide +kernel

private theorem box27686_22_gram156_run : box27686_22_gram152_right.bind (run row27686Orientation.signs 9 0x8091987091739073974087a3907350737031) = box27686_22_gram156_run0 :=
  box27686_22_gram156_run0_eq

private def box27686_22_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram156_run0 0 0 1 10 (128174959840615) false).map Grid.toRows)
private def box27686_22_gram156_left : Option (Grid 12) := box27686_22_gram156_leftRows.map Grid.ofRows
private theorem box27686_22_gram156_left_eq : splitChild? row27686Orientation.signs box27686_22_gram156_run0 0 0 1 10 (128174959840615) false = box27686_22_gram156_left := by decide +kernel

private def box27686_22_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram156_run0 0 0 1 10 (128174959840615) true).map Grid.toRows)
private def box27686_22_gram156_right : Option (Grid 12) := box27686_22_gram156_rightRows.map Grid.ofRows
private theorem box27686_22_gram156_right_eq : splitChild? row27686Orientation.signs box27686_22_gram156_run0 0 0 1 10 (128174959840615) true = box27686_22_gram156_right := by decide +kernel

private def box27686_22_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram156_left.bind (run row27686Orientation.signs 13 0xa094a983a341a041a4909870a94087a380a3a983a471a051a341))).map Grid.toRows)
private def box27686_22_gram157_run0 : Option (Grid 12) := box27686_22_gram157_run0Rows.map Grid.ofRows
private theorem box27686_22_gram157_run0_eq : (box27686_22_gram156_left.bind (run row27686Orientation.signs 13 0xa094a983a341a041a4909870a94087a380a3a983a471a051a341)) = box27686_22_gram157_run0 := by decide +kernel

private theorem box27686_22_gram157_run : box27686_22_gram156_left.bind (run row27686Orientation.signs 13 0xa094a983a341a041a4909870a94087a380a3a983a471a051a341) = box27686_22_gram157_run0 :=
  box27686_22_gram157_run0_eq

def box27686_22_gram157 : Tree 12 := .close 13 0xa094a983a341a041a4909870a94087a380a3a983a471a051a341
private theorem box27686_22_gram157_checked : box27686_22_gram157.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram156_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram157_run (by decide +kernel)

private def box27686_22_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram156_right.bind (run row27686Orientation.signs 18 0x73a88793a341a490987087a380a38793a983a341a041987087a380a3a471a051a341a041))).map Grid.toRows)
private def box27686_22_gram158_run0 : Option (Grid 12) := box27686_22_gram158_run0Rows.map Grid.ofRows
private theorem box27686_22_gram158_run0_eq : (box27686_22_gram156_right.bind (run row27686Orientation.signs 18 0x73a88793a341a490987087a380a38793a983a341a041987087a380a3a471a051a341a041)) = box27686_22_gram158_run0 := by decide +kernel

private theorem box27686_22_gram158_run : box27686_22_gram156_right.bind (run row27686Orientation.signs 18 0x73a88793a341a490987087a380a38793a983a341a041987087a380a3a471a051a341a041) = box27686_22_gram158_run0 :=
  box27686_22_gram158_run0_eq

def box27686_22_gram158 : Tree 12 := .close 18 0x73a88793a341a490987087a380a38793a983a341a041987087a380a3a471a051a341a041
private theorem box27686_22_gram158_checked : box27686_22_gram158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram156_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram158_run (by decide +kernel)

def box27686_22_gram156 : Tree 12 := .split 9 0x8091987091739073974087a3907350737031 1 10 (128174959840615) box27686_22_gram157 box27686_22_gram158
private theorem box27686_22_gram156_checked : box27686_22_gram156.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram152_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram156_run box27686_22_gram156_left_eq box27686_22_gram156_right_eq box27686_22_gram157_checked box27686_22_gram158_checked

def box27686_22_gram152 : Tree 12 := .split 8 0x974080a3a0414031a471437197417031 3 7 (-17129694464417) box27686_22_gram153 box27686_22_gram156
private theorem box27686_22_gram152_checked : box27686_22_gram152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram151_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram152_run box27686_22_gram152_left_eq box27686_22_gram152_right_eq box27686_22_gram153_checked box27686_22_gram156_checked

private def box27686_22_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram151_right.bind (run row27686Orientation.signs 5 0x403175a1a47143719741))).map Grid.toRows)
private def box27686_22_gram159_run0 : Option (Grid 12) := box27686_22_gram159_run0Rows.map Grid.ofRows
private theorem box27686_22_gram159_run0_eq : (box27686_22_gram151_right.bind (run row27686Orientation.signs 5 0x403175a1a47143719741)) = box27686_22_gram159_run0 := by decide +kernel

private theorem box27686_22_gram159_run : box27686_22_gram151_right.bind (run row27686Orientation.signs 5 0x403175a1a47143719741) = box27686_22_gram159_run0 :=
  box27686_22_gram159_run0_eq

private def box27686_22_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram159_run0 0 0 3 7 (-17129694464417) false).map Grid.toRows)
private def box27686_22_gram159_left : Option (Grid 12) := box27686_22_gram159_leftRows.map Grid.ofRows
private theorem box27686_22_gram159_left_eq : splitChild? row27686Orientation.signs box27686_22_gram159_run0 0 0 3 7 (-17129694464417) false = box27686_22_gram159_left := by decide +kernel

private def box27686_22_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram159_run0 0 0 3 7 (-17129694464417) true).map Grid.toRows)
private def box27686_22_gram159_right : Option (Grid 12) := box27686_22_gram159_rightRows.map Grid.ofRows
private theorem box27686_22_gram159_right_eq : splitChild? row27686Orientation.signs box27686_22_gram159_run0 0 0 3 7 (-17129694464417) true = box27686_22_gram159_right := by decide +kernel

private def box27686_22_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram159_left.bind (run row27686Orientation.signs 7 0x8793983191734031974043717031))).map Grid.toRows)
private def box27686_22_gram160_run0 : Option (Grid 12) := box27686_22_gram160_run0Rows.map Grid.ofRows
private theorem box27686_22_gram160_run0_eq : (box27686_22_gram159_left.bind (run row27686Orientation.signs 7 0x8793983191734031974043717031)) = box27686_22_gram160_run0 := by decide +kernel

private theorem box27686_22_gram160_run : box27686_22_gram159_left.bind (run row27686Orientation.signs 7 0x8793983191734031974043717031) = box27686_22_gram160_run0 :=
  box27686_22_gram160_run0_eq

private def box27686_22_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram160_run0 0 0 1 10 (128174959840615) false).map Grid.toRows)
private def box27686_22_gram160_left : Option (Grid 12) := box27686_22_gram160_leftRows.map Grid.ofRows
private theorem box27686_22_gram160_left_eq : splitChild? row27686Orientation.signs box27686_22_gram160_run0 0 0 1 10 (128174959840615) false = box27686_22_gram160_left := by decide +kernel

private def box27686_22_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram160_run0 0 0 1 10 (128174959840615) true).map Grid.toRows)
private def box27686_22_gram160_right : Option (Grid 12) := box27686_22_gram160_rightRows.map Grid.ofRows
private theorem box27686_22_gram160_right_eq : splitChild? row27686Orientation.signs box27686_22_gram160_run0 0 0 1 10 (128174959840615) true = box27686_22_gram160_right := by decide +kernel

private def box27686_22_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram160_left.bind (run row27686Orientation.signs 14 0x73a88793984080a38493a08380918471a341a04184a787a3a471a341))).map Grid.toRows)
private def box27686_22_gram161_run0 : Option (Grid 12) := box27686_22_gram161_run0Rows.map Grid.ofRows
private theorem box27686_22_gram161_run0_eq : (box27686_22_gram160_left.bind (run row27686Orientation.signs 14 0x73a88793984080a38493a08380918471a341a04184a787a3a471a341)) = box27686_22_gram161_run0 := by decide +kernel

private theorem box27686_22_gram161_run : box27686_22_gram160_left.bind (run row27686Orientation.signs 14 0x73a88793984080a38493a08380918471a341a04184a787a3a471a341) = box27686_22_gram161_run0 :=
  box27686_22_gram161_run0_eq

def box27686_22_gram161 : Tree 12 := .close 14 0x73a88793984080a38493a08380918471a341a04184a787a3a471a341
private theorem box27686_22_gram161_checked : box27686_22_gram161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram160_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram161_run (by decide +kernel)

private def box27686_22_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram160_right.bind (run row27686Orientation.signs 16 0x984084938471984087a380a3849380918471a341a04184a787a3a471a051a341))).map Grid.toRows)
private def box27686_22_gram162_run0 : Option (Grid 12) := box27686_22_gram162_run0Rows.map Grid.ofRows
private theorem box27686_22_gram162_run0_eq : (box27686_22_gram160_right.bind (run row27686Orientation.signs 16 0x984084938471984087a380a3849380918471a341a04184a787a3a471a051a341)) = box27686_22_gram162_run0 := by decide +kernel

private theorem box27686_22_gram162_run : box27686_22_gram160_right.bind (run row27686Orientation.signs 16 0x984084938471984087a380a3849380918471a341a04184a787a3a471a051a341) = box27686_22_gram162_run0 :=
  box27686_22_gram162_run0_eq

private def box27686_22_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram162_run0 0 0 1 7 (-128157732565063) false).map Grid.toRows)
private def box27686_22_gram162_left : Option (Grid 12) := box27686_22_gram162_leftRows.map Grid.ofRows
private theorem box27686_22_gram162_left_eq : splitChild? row27686Orientation.signs box27686_22_gram162_run0 0 0 1 7 (-128157732565063) false = box27686_22_gram162_left := by decide +kernel

private def box27686_22_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram162_run0 0 0 1 7 (-128157732565063) true).map Grid.toRows)
private def box27686_22_gram162_right : Option (Grid 12) := box27686_22_gram162_rightRows.map Grid.ofRows
private theorem box27686_22_gram162_right_eq : splitChild? row27686Orientation.signs box27686_22_gram162_run0 0 0 1 7 (-128157732565063) true = box27686_22_gram162_right := by decide +kernel

private def box27686_22_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram162_left.bind (run row27686Orientation.signs 9 0xa41040a8a09480a38493a983a471a3714371))).map Grid.toRows)
private def box27686_22_gram163_run0 : Option (Grid 12) := box27686_22_gram163_run0Rows.map Grid.ofRows
private theorem box27686_22_gram163_run0_eq : (box27686_22_gram162_left.bind (run row27686Orientation.signs 9 0xa41040a8a09480a38493a983a471a3714371)) = box27686_22_gram163_run0 := by decide +kernel

private theorem box27686_22_gram163_run : box27686_22_gram162_left.bind (run row27686Orientation.signs 9 0xa41040a8a09480a38493a983a471a3714371) = box27686_22_gram163_run0 :=
  box27686_22_gram163_run0_eq

def box27686_22_gram163 : Tree 12 := .close 9 0xa41040a8a09480a38493a983a471a3714371
private theorem box27686_22_gram163_checked : box27686_22_gram163.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram162_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram163_run (by decide +kernel)

private def box27686_22_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram162_right.bind (run row27686Orientation.signs 18 0x40a8a09480a38493a983a341a0414031a490a9409840a983a0739073a471a37143717031))).map Grid.toRows)
private def box27686_22_gram164_run0 : Option (Grid 12) := box27686_22_gram164_run0Rows.map Grid.ofRows
private theorem box27686_22_gram164_run0_eq : (box27686_22_gram162_right.bind (run row27686Orientation.signs 18 0x40a8a09480a38493a983a341a0414031a490a9409840a983a0739073a471a37143717031)) = box27686_22_gram164_run0 := by decide +kernel

private theorem box27686_22_gram164_run : box27686_22_gram162_right.bind (run row27686Orientation.signs 18 0x40a8a09480a38493a983a341a0414031a490a9409840a983a0739073a471a37143717031) = box27686_22_gram164_run0 :=
  box27686_22_gram164_run0_eq

def box27686_22_gram164 : Tree 12 := .close 18 0x40a8a09480a38493a983a341a0414031a490a9409840a983a0739073a471a37143717031
private theorem box27686_22_gram164_checked : box27686_22_gram164.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram162_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram164_run (by decide +kernel)

def box27686_22_gram162 : Tree 12 := .split 16 0x984084938471984087a380a3849380918471a341a04184a787a3a471a051a341 1 7 (-128157732565063) box27686_22_gram163 box27686_22_gram164
private theorem box27686_22_gram162_checked : box27686_22_gram162.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram160_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram162_run box27686_22_gram162_left_eq box27686_22_gram162_right_eq box27686_22_gram163_checked box27686_22_gram164_checked

def box27686_22_gram160 : Tree 12 := .split 7 0x8793983191734031974043717031 1 10 (128174959840615) box27686_22_gram161 box27686_22_gram162
private theorem box27686_22_gram160_checked : box27686_22_gram160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram159_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram160_run box27686_22_gram160_left_eq box27686_22_gram160_right_eq box27686_22_gram161_checked box27686_22_gram162_checked

private def box27686_22_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram159_right.bind (run row27686Orientation.signs 9 0x809191739073974091409073974050737031))).map Grid.toRows)
private def box27686_22_gram165_run0 : Option (Grid 12) := box27686_22_gram165_run0Rows.map Grid.ofRows
private theorem box27686_22_gram165_run0_eq : (box27686_22_gram159_right.bind (run row27686Orientation.signs 9 0x809191739073974091409073974050737031)) = box27686_22_gram165_run0 := by decide +kernel

private theorem box27686_22_gram165_run : box27686_22_gram159_right.bind (run row27686Orientation.signs 9 0x809191739073974091409073974050737031) = box27686_22_gram165_run0 :=
  box27686_22_gram165_run0_eq

private def box27686_22_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram165_run0 0 0 1 10 (128174959840615) false).map Grid.toRows)
private def box27686_22_gram165_left : Option (Grid 12) := box27686_22_gram165_leftRows.map Grid.ofRows
private theorem box27686_22_gram165_left_eq : splitChild? row27686Orientation.signs box27686_22_gram165_run0 0 0 1 10 (128174959840615) false = box27686_22_gram165_left := by decide +kernel

private def box27686_22_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram165_run0 0 0 1 10 (128174959840615) true).map Grid.toRows)
private def box27686_22_gram165_right : Option (Grid 12) := box27686_22_gram165_rightRows.map Grid.ofRows
private theorem box27686_22_gram165_right_eq : splitChild? row27686Orientation.signs box27686_22_gram165_run0 0 0 1 10 (128174959840615) true = box27686_22_gram165_right := by decide +kernel

private def box27686_22_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram165_left.bind (run row27686Orientation.signs 20 0x73a887939873984087a380a38471a341a49084a787938493a983987187a3a341a041a940a471a051))).map Grid.toRows)
private def box27686_22_gram166_run0 : Option (Grid 12) := box27686_22_gram166_run0Rows.map Grid.ofRows
private theorem box27686_22_gram166_run0_eq : (box27686_22_gram165_left.bind (run row27686Orientation.signs 20 0x73a887939873984087a380a38471a341a49084a787938493a983987187a3a341a041a940a471a051)) = box27686_22_gram166_run0 := by decide +kernel

private theorem box27686_22_gram166_run : box27686_22_gram165_left.bind (run row27686Orientation.signs 20 0x73a887939873984087a380a38471a341a49084a787938493a983987187a3a341a041a940a471a051) = box27686_22_gram166_run0 :=
  box27686_22_gram166_run0_eq

def box27686_22_gram166 : Tree 12 := .close 20 0x73a887939873984087a380a38471a341a49084a787938493a983987187a3a341a041a940a471a051
private theorem box27686_22_gram166_checked : box27686_22_gram166.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram165_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram166_run (by decide +kernel)

private def box27686_22_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram165_right.bind (run row27686Orientation.signs 16 0x84939840847184a78793984084a7879384938073987187a3a341a041a471a051))).map Grid.toRows)
private def box27686_22_gram167_run0 : Option (Grid 12) := box27686_22_gram167_run0Rows.map Grid.ofRows
private theorem box27686_22_gram167_run0_eq : (box27686_22_gram165_right.bind (run row27686Orientation.signs 16 0x84939840847184a78793984084a7879384938073987187a3a341a041a471a051)) = box27686_22_gram167_run0 := by decide +kernel

private theorem box27686_22_gram167_run : box27686_22_gram165_right.bind (run row27686Orientation.signs 16 0x84939840847184a78793984084a7879384938073987187a3a341a041a471a051) = box27686_22_gram167_run0 :=
  box27686_22_gram167_run0_eq

private def box27686_22_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram167_run0 0 0 1 7 (-128157732565063) false).map Grid.toRows)
private def box27686_22_gram167_left : Option (Grid 12) := box27686_22_gram167_leftRows.map Grid.ofRows
private theorem box27686_22_gram167_left_eq : splitChild? row27686Orientation.signs box27686_22_gram167_run0 0 0 1 7 (-128157732565063) false = box27686_22_gram167_left := by decide +kernel

private def box27686_22_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram167_run0 0 0 1 7 (-128157732565063) true).map Grid.toRows)
private def box27686_22_gram167_right : Option (Grid 12) := box27686_22_gram167_rightRows.map Grid.ofRows
private theorem box27686_22_gram167_right_eq : splitChild? row27686Orientation.signs box27686_22_gram167_run0 0 0 1 7 (-128157732565063) true = box27686_22_gram167_right := by decide +kernel

private def box27686_22_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram167_left.bind (run row27686Orientation.signs 9 0xa031a370a310a094a983a471a37170319840))).map Grid.toRows)
private def box27686_22_gram168_run0 : Option (Grid 12) := box27686_22_gram168_run0Rows.map Grid.ofRows
private theorem box27686_22_gram168_run0_eq : (box27686_22_gram167_left.bind (run row27686Orientation.signs 9 0xa031a370a310a094a983a471a37170319840)) = box27686_22_gram168_run0 := by decide +kernel

private theorem box27686_22_gram168_run : box27686_22_gram167_left.bind (run row27686Orientation.signs 9 0xa031a370a310a094a983a471a37170319840) = box27686_22_gram168_run0 :=
  box27686_22_gram168_run0_eq

def box27686_22_gram168 : Tree 12 := .close 9 0xa031a370a310a094a983a471a37170319840
private theorem box27686_22_gram168_checked : box27686_22_gram168.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram167_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram168_run (by decide +kernel)

private def box27686_22_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram167_right.bind (run row27686Orientation.signs 25 0xa083a073a3417031a490a37073a880a7a0948793a983a341a490a940984097408493a9839073a4718471a371437170319840))).map Grid.toRows)
private def box27686_22_gram169_run0 : Option (Grid 12) := box27686_22_gram169_run0Rows.map Grid.ofRows
private theorem box27686_22_gram169_run0_eq : (box27686_22_gram167_right.bind (run row27686Orientation.signs 25 0xa083a073a3417031a490a37073a880a7a0948793a983a341a490a940984097408493a9839073a4718471a371437170319840)) = box27686_22_gram169_run0 := by decide +kernel

private theorem box27686_22_gram169_run : box27686_22_gram167_right.bind (run row27686Orientation.signs 25 0xa083a073a3417031a490a37073a880a7a0948793a983a341a490a940984097408493a9839073a4718471a371437170319840) = box27686_22_gram169_run0 :=
  box27686_22_gram169_run0_eq

def box27686_22_gram169 : Tree 12 := .close 25 0xa083a073a3417031a490a37073a880a7a0948793a983a341a490a940984097408493a9839073a4718471a371437170319840
private theorem box27686_22_gram169_checked : box27686_22_gram169.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram167_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram169_run (by decide +kernel)

def box27686_22_gram167 : Tree 12 := .split 16 0x84939840847184a78793984084a7879384938073987187a3a341a041a471a051 1 7 (-128157732565063) box27686_22_gram168 box27686_22_gram169
private theorem box27686_22_gram167_checked : box27686_22_gram167.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram165_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram167_run box27686_22_gram167_left_eq box27686_22_gram167_right_eq box27686_22_gram168_checked box27686_22_gram169_checked

def box27686_22_gram165 : Tree 12 := .split 9 0x809191739073974091409073974050737031 1 10 (128174959840615) box27686_22_gram166 box27686_22_gram167
private theorem box27686_22_gram165_checked : box27686_22_gram165.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram159_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram165_run box27686_22_gram165_left_eq box27686_22_gram165_right_eq box27686_22_gram166_checked box27686_22_gram167_checked

def box27686_22_gram159 : Tree 12 := .split 5 0x403175a1a47143719741 3 7 (-17129694464417) box27686_22_gram160 box27686_22_gram165
private theorem box27686_22_gram159_checked : box27686_22_gram159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram151_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram159_run box27686_22_gram159_left_eq box27686_22_gram159_right_eq box27686_22_gram160_checked box27686_22_gram165_checked

def box27686_22_gram151 : Tree 12 := .split 5 0xa341437575a154a1a941 1 7 (-139549281893457) box27686_22_gram152 box27686_22_gram159
theorem box27686_22_gram151_checked : box27686_22_gram151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram150_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram151_run box27686_22_gram151_left_eq box27686_22_gram151_right_eq box27686_22_gram152_checked box27686_22_gram159_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
