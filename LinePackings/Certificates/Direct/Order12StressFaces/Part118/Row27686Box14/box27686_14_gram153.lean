module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_14_gram153_run : box27686_14_gram127_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram127_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram127_right

private def box27686_14_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram127_right 0 0 1 7 (-137029133327611) false).map Grid.toRows)
private def box27686_14_gram153_left : Option (Grid 12) := box27686_14_gram153_leftRows.map Grid.ofRows
private theorem box27686_14_gram153_left_eq : splitChild? row27686Orientation.signs box27686_14_gram127_right 0 0 1 7 (-137029133327611) false = box27686_14_gram153_left := by decide +kernel

private def box27686_14_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram127_right 0 0 1 7 (-137029133327611) true).map Grid.toRows)
private def box27686_14_gram153_right : Option (Grid 12) := box27686_14_gram153_rightRows.map Grid.ofRows
private theorem box27686_14_gram153_right_eq : splitChild? row27686Orientation.signs box27686_14_gram127_right 0 0 1 7 (-137029133327611) true = box27686_14_gram153_right := by decide +kernel

private def box27686_14_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram153_left.bind (run row27686Orientation.signs 5 0x4370a974507397417031))).map Grid.toRows)
private def box27686_14_gram154_run0 : Option (Grid 12) := box27686_14_gram154_run0Rows.map Grid.ofRows
private theorem box27686_14_gram154_run0_eq : (box27686_14_gram153_left.bind (run row27686Orientation.signs 5 0x4370a974507397417031)) = box27686_14_gram154_run0 := by decide +kernel

private theorem box27686_14_gram154_run : box27686_14_gram153_left.bind (run row27686Orientation.signs 5 0x4370a974507397417031) = box27686_14_gram154_run0 :=
  box27686_14_gram154_run0_eq

private def box27686_14_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram154_run0 0 0 1 10 (137029133327610) false).map Grid.toRows)
private def box27686_14_gram154_left : Option (Grid 12) := box27686_14_gram154_leftRows.map Grid.ofRows
private theorem box27686_14_gram154_left_eq : splitChild? row27686Orientation.signs box27686_14_gram154_run0 0 0 1 10 (137029133327610) false = box27686_14_gram154_left := by decide +kernel

private def box27686_14_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram154_run0 0 0 1 10 (137029133327610) true).map Grid.toRows)
private def box27686_14_gram154_right : Option (Grid 12) := box27686_14_gram154_rightRows.map Grid.ofRows
private theorem box27686_14_gram154_right_eq : splitChild? row27686Orientation.signs box27686_14_gram154_run0 0 0 1 10 (137029133327610) true = box27686_14_gram154_right := by decide +kernel

private def box27686_14_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram154_left.bind (run row27686Orientation.signs 3 0xa471a051a341))).map Grid.toRows)
private def box27686_14_gram155_run0 : Option (Grid 12) := box27686_14_gram155_run0Rows.map Grid.ofRows
private theorem box27686_14_gram155_run0_eq : (box27686_14_gram154_left.bind (run row27686Orientation.signs 3 0xa471a051a341)) = box27686_14_gram155_run0 := by decide +kernel

private theorem box27686_14_gram155_run : box27686_14_gram154_left.bind (run row27686Orientation.signs 3 0xa471a051a341) = box27686_14_gram155_run0 :=
  box27686_14_gram155_run0_eq

private def box27686_14_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram155_run0 0 0 3 7 (3140040204500) false).map Grid.toRows)
private def box27686_14_gram155_left : Option (Grid 12) := box27686_14_gram155_leftRows.map Grid.ofRows
private theorem box27686_14_gram155_left_eq : splitChild? row27686Orientation.signs box27686_14_gram155_run0 0 0 3 7 (3140040204500) false = box27686_14_gram155_left := by decide +kernel

private def box27686_14_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram155_run0 0 0 3 7 (3140040204500) true).map Grid.toRows)
private def box27686_14_gram155_right : Option (Grid 12) := box27686_14_gram155_rightRows.map Grid.ofRows
private theorem box27686_14_gram155_right_eq : splitChild? row27686Orientation.signs box27686_14_gram155_run0 0 0 3 7 (3140040204500) true = box27686_14_gram155_right := by decide +kernel

private def box27686_14_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram155_left.bind (run row27686Orientation.signs 32 0x73a88793a341a490987087a38793a9838073a341a490987087a38793a983a341a4909870a9408793a98380739870974087a390738073a341a0414031974087a3a37143717031))).map Grid.toRows)
private def box27686_14_gram156_run0 : Option (Grid 12) := box27686_14_gram156_run0Rows.map Grid.ofRows
private theorem box27686_14_gram156_run0_eq : (box27686_14_gram155_left.bind (run row27686Orientation.signs 32 0x73a88793a341a490987087a38793a9838073a341a490987087a38793a983a341a4909870a9408793a98380739870974087a390738073a341a0414031974087a3a37143717031)) = box27686_14_gram156_run0 := by decide +kernel

private def box27686_14_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram156_run0.bind (run row27686Orientation.signs 3 0x73a88793a341))).map Grid.toRows)
private def box27686_14_gram156_run32 : Option (Grid 12) := box27686_14_gram156_run32Rows.map Grid.ofRows
private theorem box27686_14_gram156_run32_eq : (box27686_14_gram156_run0.bind (run row27686Orientation.signs 3 0x73a88793a341)) = box27686_14_gram156_run32 := by decide +kernel

private theorem box27686_14_gram156_run : box27686_14_gram155_left.bind (run row27686Orientation.signs 35 0x73a88793a341a490987087a38793a9838073a341a490987087a38793a983a341a4909870a9408793a98380739870974087a390738073a341a0414031974087a3a37143717031) = box27686_14_gram156_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x73a88793a341a490987087a38793a9838073a341a490987087a38793a983a341a4909870a9408793a98380739870974087a390738073a341a0414031974087a3a37143717031 box27686_14_gram156_run0_eq (box27686_14_gram156_run32_eq)

def box27686_14_gram156 : Tree 12 := .close 35 0x73a88793a341a490987087a38793a9838073a341a490987087a38793a983a341a4909870a9408793a98380739870974087a390738073a341a0414031974087a3a37143717031
private theorem box27686_14_gram156_checked : box27686_14_gram156.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram155_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram156_run (by decide +kernel)

private def box27686_14_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram155_right.bind (run row27686Orientation.signs 22 0x73a88793a341a4909870a9408793a983a07380739870974087a390738073a3414031a370974087a343717031))).map Grid.toRows)
private def box27686_14_gram157_run0 : Option (Grid 12) := box27686_14_gram157_run0Rows.map Grid.ofRows
private theorem box27686_14_gram157_run0_eq : (box27686_14_gram155_right.bind (run row27686Orientation.signs 22 0x73a88793a341a4909870a9408793a983a07380739870974087a390738073a3414031a370974087a343717031)) = box27686_14_gram157_run0 := by decide +kernel

private theorem box27686_14_gram157_run : box27686_14_gram155_right.bind (run row27686Orientation.signs 22 0x73a88793a341a4909870a9408793a983a07380739870974087a390738073a3414031a370974087a343717031) = box27686_14_gram157_run0 :=
  box27686_14_gram157_run0_eq

def box27686_14_gram157 : Tree 12 := .close 22 0x73a88793a341a4909870a9408793a983a07380739870974087a390738073a3414031a370974087a343717031
private theorem box27686_14_gram157_checked : box27686_14_gram157.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram155_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram157_run (by decide +kernel)

def box27686_14_gram155 : Tree 12 := .split 3 0xa471a051a341 3 7 (3140040204500) box27686_14_gram156 box27686_14_gram157
private theorem box27686_14_gram155_checked : box27686_14_gram155.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram154_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram155_run box27686_14_gram155_left_eq box27686_14_gram155_right_eq box27686_14_gram156_checked box27686_14_gram157_checked

private def box27686_14_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram154_right.bind (run row27686Orientation.signs 4 0x87a375a1a051a341))).map Grid.toRows)
private def box27686_14_gram158_run0 : Option (Grid 12) := box27686_14_gram158_run0Rows.map Grid.ofRows
private theorem box27686_14_gram158_run0_eq : (box27686_14_gram154_right.bind (run row27686Orientation.signs 4 0x87a375a1a051a341)) = box27686_14_gram158_run0 := by decide +kernel

private theorem box27686_14_gram158_run : box27686_14_gram154_right.bind (run row27686Orientation.signs 4 0x87a375a1a051a341) = box27686_14_gram158_run0 :=
  box27686_14_gram158_run0_eq

private def box27686_14_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram158_run0 0 0 3 7 (3140040204500) false).map Grid.toRows)
private def box27686_14_gram158_left : Option (Grid 12) := box27686_14_gram158_leftRows.map Grid.ofRows
private theorem box27686_14_gram158_left_eq : splitChild? row27686Orientation.signs box27686_14_gram158_run0 0 0 3 7 (3140040204500) false = box27686_14_gram158_left := by decide +kernel

private def box27686_14_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram158_run0 0 0 3 7 (3140040204500) true).map Grid.toRows)
private def box27686_14_gram158_right : Option (Grid 12) := box27686_14_gram158_rightRows.map Grid.ofRows
private theorem box27686_14_gram158_right_eq : splitChild? row27686Orientation.signs box27686_14_gram158_run0 0 0 3 7 (3140040204500) true = box27686_14_gram158_right := by decide +kernel

private def box27686_14_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram158_left.bind (run row27686Orientation.signs 7 0x8793987090738073974087a37031))).map Grid.toRows)
private def box27686_14_gram159_run0 : Option (Grid 12) := box27686_14_gram159_run0Rows.map Grid.ofRows
private theorem box27686_14_gram159_run0_eq : (box27686_14_gram158_left.bind (run row27686Orientation.signs 7 0x8793987090738073974087a37031)) = box27686_14_gram159_run0 := by decide +kernel

private theorem box27686_14_gram159_run : box27686_14_gram158_left.bind (run row27686Orientation.signs 7 0x8793987090738073974087a37031) = box27686_14_gram159_run0 :=
  box27686_14_gram159_run0_eq

private def box27686_14_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram159_run0 0 0 1 7 (-148617386513094) false).map Grid.toRows)
private def box27686_14_gram159_left : Option (Grid 12) := box27686_14_gram159_leftRows.map Grid.ofRows
private theorem box27686_14_gram159_left_eq : splitChild? row27686Orientation.signs box27686_14_gram159_run0 0 0 1 7 (-148617386513094) false = box27686_14_gram159_left := by decide +kernel

private def box27686_14_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram159_run0 0 0 1 7 (-148617386513094) true).map Grid.toRows)
private def box27686_14_gram159_right : Option (Grid 12) := box27686_14_gram159_rightRows.map Grid.ofRows
private theorem box27686_14_gram159_right_eq : splitChild? row27686Orientation.signs box27686_14_gram159_run0 0 0 1 7 (-148617386513094) true = box27686_14_gram159_right := by decide +kernel

private def box27686_14_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram159_left.bind (run row27686Orientation.signs 4 0x73a8a37553717531))).map Grid.toRows)
private def box27686_14_gram160_run0 : Option (Grid 12) := box27686_14_gram160_run0Rows.map Grid.ofRows
private theorem box27686_14_gram160_run0_eq : (box27686_14_gram159_left.bind (run row27686Orientation.signs 4 0x73a8a37553717531)) = box27686_14_gram160_run0 := by decide +kernel

private theorem box27686_14_gram160_run : box27686_14_gram159_left.bind (run row27686Orientation.signs 4 0x73a8a37553717531) = box27686_14_gram160_run0 :=
  box27686_14_gram160_run0_eq

def box27686_14_gram160 : Tree 12 := .close 4 0x73a8a37553717531
private theorem box27686_14_gram160_checked : box27686_14_gram160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram159_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram160_run (by decide +kernel)

private def box27686_14_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram159_right.bind (run row27686Orientation.signs 21 0x40a9a9b8a073ba81b198a3878793b19398739173a9409740b39898734031987087a3a471a37143717031))).map Grid.toRows)
private def box27686_14_gram161_run0 : Option (Grid 12) := box27686_14_gram161_run0Rows.map Grid.ofRows
private theorem box27686_14_gram161_run0_eq : (box27686_14_gram159_right.bind (run row27686Orientation.signs 21 0x40a9a9b8a073ba81b198a3878793b19398739173a9409740b39898734031987087a3a471a37143717031)) = box27686_14_gram161_run0 := by decide +kernel

private theorem box27686_14_gram161_run : box27686_14_gram159_right.bind (run row27686Orientation.signs 21 0x40a9a9b8a073ba81b198a3878793b19398739173a9409740b39898734031987087a3a471a37143717031) = box27686_14_gram161_run0 :=
  box27686_14_gram161_run0_eq

def box27686_14_gram161 : Tree 12 := .close 21 0x40a9a9b8a073ba81b198a3878793b19398739173a9409740b39898734031987087a3a471a37143717031
private theorem box27686_14_gram161_checked : box27686_14_gram161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram159_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram161_run (by decide +kernel)

def box27686_14_gram159 : Tree 12 := .split 7 0x8793987090738073974087a37031 1 7 (-148617386513094) box27686_14_gram160 box27686_14_gram161
private theorem box27686_14_gram159_checked : box27686_14_gram159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram158_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram159_run box27686_14_gram159_left_eq box27686_14_gram159_right_eq box27686_14_gram160_checked box27686_14_gram161_checked

private def box27686_14_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram158_right.bind (run row27686Orientation.signs 23 0x73a8a37575a387939873a341a4909870a940974087a3a983a0739073a35198709740a37580735371437175317031))).map Grid.toRows)
private def box27686_14_gram162_run0 : Option (Grid 12) := box27686_14_gram162_run0Rows.map Grid.ofRows
private theorem box27686_14_gram162_run0_eq : (box27686_14_gram158_right.bind (run row27686Orientation.signs 23 0x73a8a37575a387939873a341a4909870a940974087a3a983a0739073a35198709740a37580735371437175317031)) = box27686_14_gram162_run0 := by decide +kernel

private theorem box27686_14_gram162_run : box27686_14_gram158_right.bind (run row27686Orientation.signs 23 0x73a8a37575a387939873a341a4909870a940974087a3a983a0739073a35198709740a37580735371437175317031) = box27686_14_gram162_run0 :=
  box27686_14_gram162_run0_eq

def box27686_14_gram162 : Tree 12 := .close 23 0x73a8a37575a387939873a341a4909870a940974087a3a983a0739073a35198709740a37580735371437175317031
private theorem box27686_14_gram162_checked : box27686_14_gram162.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram158_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram162_run (by decide +kernel)

def box27686_14_gram158 : Tree 12 := .split 4 0x87a375a1a051a341 3 7 (3140040204500) box27686_14_gram159 box27686_14_gram162
private theorem box27686_14_gram158_checked : box27686_14_gram158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram154_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram158_run box27686_14_gram158_left_eq box27686_14_gram158_right_eq box27686_14_gram159_checked box27686_14_gram162_checked

def box27686_14_gram154 : Tree 12 := .split 5 0x4370a974507397417031 1 10 (137029133327610) box27686_14_gram155 box27686_14_gram158
private theorem box27686_14_gram154_checked : box27686_14_gram154.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram153_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram154_run box27686_14_gram154_left_eq box27686_14_gram154_right_eq box27686_14_gram155_checked box27686_14_gram158_checked

private def box27686_14_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram153_right.bind (run row27686Orientation.signs 6 0x9740a9419741914343717031))).map Grid.toRows)
private def box27686_14_gram163_run0 : Option (Grid 12) := box27686_14_gram163_run0Rows.map Grid.ofRows
private theorem box27686_14_gram163_run0_eq : (box27686_14_gram153_right.bind (run row27686Orientation.signs 6 0x9740a9419741914343717031)) = box27686_14_gram163_run0 := by decide +kernel

private theorem box27686_14_gram163_run : box27686_14_gram153_right.bind (run row27686Orientation.signs 6 0x9740a9419741914343717031) = box27686_14_gram163_run0 :=
  box27686_14_gram163_run0_eq

private def box27686_14_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram163_run0 0 0 1 10 (137029133327610) false).map Grid.toRows)
private def box27686_14_gram163_left : Option (Grid 12) := box27686_14_gram163_leftRows.map Grid.ofRows
private theorem box27686_14_gram163_left_eq : splitChild? row27686Orientation.signs box27686_14_gram163_run0 0 0 1 10 (137029133327610) false = box27686_14_gram163_left := by decide +kernel

private def box27686_14_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram163_run0 0 0 1 10 (137029133327610) true).map Grid.toRows)
private def box27686_14_gram163_right : Option (Grid 12) := box27686_14_gram163_rightRows.map Grid.ofRows
private theorem box27686_14_gram163_right_eq : splitChild? row27686Orientation.signs box27686_14_gram163_run0 0 0 1 10 (137029133327610) true = box27686_14_gram163_right := by decide +kernel

private theorem box27686_14_gram164_run : box27686_14_gram163_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram163_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram163_left

private def box27686_14_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram163_left 0 0 3 7 (3140040204500) false).map Grid.toRows)
private def box27686_14_gram164_left : Option (Grid 12) := box27686_14_gram164_leftRows.map Grid.ofRows
private theorem box27686_14_gram164_left_eq : splitChild? row27686Orientation.signs box27686_14_gram163_left 0 0 3 7 (3140040204500) false = box27686_14_gram164_left := by decide +kernel

private def box27686_14_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram163_left 0 0 3 7 (3140040204500) true).map Grid.toRows)
private def box27686_14_gram164_right : Option (Grid 12) := box27686_14_gram164_rightRows.map Grid.ofRows
private theorem box27686_14_gram164_right_eq : splitChild? row27686Orientation.signs box27686_14_gram163_left 0 0 3 7 (3140040204500) true = box27686_14_gram164_right := by decide +kernel

private theorem box27686_14_gram165_run : box27686_14_gram164_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram164_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram164_left

private def box27686_14_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram164_left 0 0 1 7 (-125440880142128) false).map Grid.toRows)
private def box27686_14_gram165_left : Option (Grid 12) := box27686_14_gram165_leftRows.map Grid.ofRows
private theorem box27686_14_gram165_left_eq : splitChild? row27686Orientation.signs box27686_14_gram164_left 0 0 1 7 (-125440880142128) false = box27686_14_gram165_left := by decide +kernel

private def box27686_14_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram164_left 0 0 1 7 (-125440880142128) true).map Grid.toRows)
private def box27686_14_gram165_right : Option (Grid 12) := box27686_14_gram165_rightRows.map Grid.ofRows
private theorem box27686_14_gram165_right_eq : splitChild? row27686Orientation.signs box27686_14_gram164_left 0 0 1 7 (-125440880142128) true = box27686_14_gram165_right := by decide +kernel

private def box27686_14_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram165_left.bind (run row27686Orientation.signs 11 0xa094a9839870974087a380a3a0739073a471a3717031))).map Grid.toRows)
private def box27686_14_gram166_run0 : Option (Grid 12) := box27686_14_gram166_run0Rows.map Grid.ofRows
private theorem box27686_14_gram166_run0_eq : (box27686_14_gram165_left.bind (run row27686Orientation.signs 11 0xa094a9839870974087a380a3a0739073a471a3717031)) = box27686_14_gram166_run0 := by decide +kernel

private theorem box27686_14_gram166_run : box27686_14_gram165_left.bind (run row27686Orientation.signs 11 0xa094a9839870974087a380a3a0739073a471a3717031) = box27686_14_gram166_run0 :=
  box27686_14_gram166_run0_eq

def box27686_14_gram166 : Tree 12 := .close 11 0xa094a9839870974087a380a3a0739073a471a3717031
private theorem box27686_14_gram166_checked : box27686_14_gram166.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram165_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram166_run (by decide +kernel)

private def box27686_14_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram165_right.bind (run row27686Orientation.signs 16 0xa094a0848493a9839873807380919871a041403187a39173a073a471a3714371))).map Grid.toRows)
private def box27686_14_gram167_run0 : Option (Grid 12) := box27686_14_gram167_run0Rows.map Grid.ofRows
private theorem box27686_14_gram167_run0_eq : (box27686_14_gram165_right.bind (run row27686Orientation.signs 16 0xa094a0848493a9839873807380919871a041403187a39173a073a471a3714371)) = box27686_14_gram167_run0 := by decide +kernel

private theorem box27686_14_gram167_run : box27686_14_gram165_right.bind (run row27686Orientation.signs 16 0xa094a0848493a9839873807380919871a041403187a39173a073a471a3714371) = box27686_14_gram167_run0 :=
  box27686_14_gram167_run0_eq

def box27686_14_gram167 : Tree 12 := .close 16 0xa094a0848493a9839873807380919871a041403187a39173a073a471a3714371
private theorem box27686_14_gram167_checked : box27686_14_gram167.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram165_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram167_run (by decide +kernel)

def box27686_14_gram165 : Tree 12 := .split 0 0x0 1 7 (-125440880142128) box27686_14_gram166 box27686_14_gram167
private theorem box27686_14_gram165_checked : box27686_14_gram165.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram164_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram165_run box27686_14_gram165_left_eq box27686_14_gram165_right_eq box27686_14_gram166_checked box27686_14_gram167_checked

private def box27686_14_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram164_right.bind (run row27686Orientation.signs 2 0x87a3a371))).map Grid.toRows)
private def box27686_14_gram168_run0 : Option (Grid 12) := box27686_14_gram168_run0Rows.map Grid.ofRows
private theorem box27686_14_gram168_run0_eq : (box27686_14_gram164_right.bind (run row27686Orientation.signs 2 0x87a3a371)) = box27686_14_gram168_run0 := by decide +kernel

private theorem box27686_14_gram168_run : box27686_14_gram164_right.bind (run row27686Orientation.signs 2 0x87a3a371) = box27686_14_gram168_run0 :=
  box27686_14_gram168_run0_eq

private def box27686_14_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram168_run0 0 0 1 7 (-125440880142128) false).map Grid.toRows)
private def box27686_14_gram168_left : Option (Grid 12) := box27686_14_gram168_leftRows.map Grid.ofRows
private theorem box27686_14_gram168_left_eq : splitChild? row27686Orientation.signs box27686_14_gram168_run0 0 0 1 7 (-125440880142128) false = box27686_14_gram168_left := by decide +kernel

private def box27686_14_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram168_run0 0 0 1 7 (-125440880142128) true).map Grid.toRows)
private def box27686_14_gram168_right : Option (Grid 12) := box27686_14_gram168_rightRows.map Grid.ofRows
private theorem box27686_14_gram168_right_eq : splitChild? row27686Orientation.signs box27686_14_gram168_run0 0 0 1 7 (-125440880142128) true = box27686_14_gram168_right := by decide +kernel

private def box27686_14_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram168_left.bind (run row27686Orientation.signs 13 0xa094a9839873a07390739870974087a390738073a471a3717031))).map Grid.toRows)
private def box27686_14_gram169_run0 : Option (Grid 12) := box27686_14_gram169_run0Rows.map Grid.ofRows
private theorem box27686_14_gram169_run0_eq : (box27686_14_gram168_left.bind (run row27686Orientation.signs 13 0xa094a9839873a07390739870974087a390738073a471a3717031)) = box27686_14_gram169_run0 := by decide +kernel

private theorem box27686_14_gram169_run : box27686_14_gram168_left.bind (run row27686Orientation.signs 13 0xa094a9839873a07390739870974087a390738073a471a3717031) = box27686_14_gram169_run0 :=
  box27686_14_gram169_run0_eq

def box27686_14_gram169 : Tree 12 := .close 13 0xa094a9839873a07390739870974087a390738073a471a3717031
private theorem box27686_14_gram169_checked : box27686_14_gram169.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram168_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram169_run (by decide +kernel)

private def box27686_14_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram168_right.bind (run row27686Orientation.signs 15 0xa094a0848493a9839873a073907380739871974087a3a471a37143717031))).map Grid.toRows)
private def box27686_14_gram170_run0 : Option (Grid 12) := box27686_14_gram170_run0Rows.map Grid.ofRows
private theorem box27686_14_gram170_run0_eq : (box27686_14_gram168_right.bind (run row27686Orientation.signs 15 0xa094a0848493a9839873a073907380739871974087a3a471a37143717031)) = box27686_14_gram170_run0 := by decide +kernel

private theorem box27686_14_gram170_run : box27686_14_gram168_right.bind (run row27686Orientation.signs 15 0xa094a0848493a9839873a073907380739871974087a3a471a37143717031) = box27686_14_gram170_run0 :=
  box27686_14_gram170_run0_eq

def box27686_14_gram170 : Tree 12 := .close 15 0xa094a0848493a9839873a073907380739871974087a3a471a37143717031
private theorem box27686_14_gram170_checked : box27686_14_gram170.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram168_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram170_run (by decide +kernel)

def box27686_14_gram168 : Tree 12 := .split 2 0x87a3a371 1 7 (-125440880142128) box27686_14_gram169 box27686_14_gram170
private theorem box27686_14_gram168_checked : box27686_14_gram168.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram164_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram168_run box27686_14_gram168_left_eq box27686_14_gram168_right_eq box27686_14_gram169_checked box27686_14_gram170_checked

def box27686_14_gram164 : Tree 12 := .split 0 0x0 3 7 (3140040204500) box27686_14_gram165 box27686_14_gram168
private theorem box27686_14_gram164_checked : box27686_14_gram164.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram163_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram164_run box27686_14_gram164_left_eq box27686_14_gram164_right_eq box27686_14_gram165_checked box27686_14_gram168_checked

private def box27686_14_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram163_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471))).map Grid.toRows)
private def box27686_14_gram171_run0 : Option (Grid 12) := box27686_14_gram171_run0Rows.map Grid.ofRows
private theorem box27686_14_gram171_run0_eq : (box27686_14_gram163_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471)) = box27686_14_gram171_run0 := by decide +kernel

private theorem box27686_14_gram171_run : box27686_14_gram163_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471) = box27686_14_gram171_run0 :=
  box27686_14_gram171_run0_eq

private def box27686_14_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram171_run0 0 0 3 7 (3140040204500) false).map Grid.toRows)
private def box27686_14_gram171_left : Option (Grid 12) := box27686_14_gram171_leftRows.map Grid.ofRows
private theorem box27686_14_gram171_left_eq : splitChild? row27686Orientation.signs box27686_14_gram171_run0 0 0 3 7 (3140040204500) false = box27686_14_gram171_left := by decide +kernel

private def box27686_14_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram171_run0 0 0 3 7 (3140040204500) true).map Grid.toRows)
private def box27686_14_gram171_right : Option (Grid 12) := box27686_14_gram171_rightRows.map Grid.ofRows
private theorem box27686_14_gram171_right_eq : splitChild? row27686Orientation.signs box27686_14_gram171_run0 0 0 3 7 (3140040204500) true = box27686_14_gram171_right := by decide +kernel

private def box27686_14_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram171_left.bind (run row27686Orientation.signs 26 0x84a7879384938091984084a787938493917390739840974084a78793849390738073809198714031974087a39173907343717031))).map Grid.toRows)
private def box27686_14_gram172_run0 : Option (Grid 12) := box27686_14_gram172_run0Rows.map Grid.ofRows
private theorem box27686_14_gram172_run0_eq : (box27686_14_gram171_left.bind (run row27686Orientation.signs 26 0x84a7879384938091984084a787938493917390739840974084a78793849390738073809198714031974087a39173907343717031)) = box27686_14_gram172_run0 := by decide +kernel

private theorem box27686_14_gram172_run : box27686_14_gram171_left.bind (run row27686Orientation.signs 26 0x84a7879384938091984084a787938493917390739840974084a78793849390738073809198714031974087a39173907343717031) = box27686_14_gram172_run0 :=
  box27686_14_gram172_run0_eq

private def box27686_14_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram172_run0 0 0 1 7 (-125440880142128) false).map Grid.toRows)
private def box27686_14_gram172_left : Option (Grid 12) := box27686_14_gram172_leftRows.map Grid.ofRows
private theorem box27686_14_gram172_left_eq : splitChild? row27686Orientation.signs box27686_14_gram172_run0 0 0 1 7 (-125440880142128) false = box27686_14_gram172_left := by decide +kernel

private def box27686_14_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram172_run0 0 0 1 7 (-125440880142128) true).map Grid.toRows)
private def box27686_14_gram172_right : Option (Grid 12) := box27686_14_gram172_rightRows.map Grid.ofRows
private theorem box27686_14_gram172_right_eq : splitChild? row27686Orientation.signs box27686_14_gram172_run0 0 0 1 7 (-125440880142128) true = box27686_14_gram172_right := by decide +kernel

private def box27686_14_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram172_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b193987391738173a9409740b3988793987352735371a041403132709840974084a787a38793849390738073a471a3714371753170319840))).map Grid.toRows)
private def box27686_14_gram173_run0 : Option (Grid 12) := box27686_14_gram173_run0Rows.map Grid.ofRows
private theorem box27686_14_gram173_run0_eq : (box27686_14_gram172_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b193987391738173a9409740b3988793987352735371a041403132709840974084a787a38793849390738073a471a3714371753170319840)) = box27686_14_gram173_run0 := by decide +kernel

private def box27686_14_gram173_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram173_run0.bind (run row27686Orientation.signs 7 0x52b6b265b573b273b781b3a9a9b8))).map Grid.toRows)
private def box27686_14_gram173_run32 : Option (Grid 12) := box27686_14_gram173_run32Rows.map Grid.ofRows
private theorem box27686_14_gram173_run32_eq : (box27686_14_gram173_run0.bind (run row27686Orientation.signs 7 0x52b6b265b573b273b781b3a9a9b8)) = box27686_14_gram173_run32 := by decide +kernel

private theorem box27686_14_gram173_run : box27686_14_gram172_left.bind (run row27686Orientation.signs 39 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b193987391738173a9409740b3988793987352735371a041403132709840974084a787a38793849390738073a471a3714371753170319840) = box27686_14_gram173_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b193987391738173a9409740b3988793987352735371a041403132709840974084a787a38793849390738073a471a3714371753170319840 box27686_14_gram173_run0_eq (box27686_14_gram173_run32_eq)

def box27686_14_gram173 : Tree 12 := .close 39 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b193987391738173a9409740b3988793987352735371a041403132709840974084a787a38793849390738073a471a3714371753170319840
private theorem box27686_14_gram173_checked : box27686_14_gram173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram172_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram173_run (by decide +kernel)

private def box27686_14_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram172_right.bind (run row27686Orientation.signs 26 0x9073a9409740b783b398879398739073a0515031974090735371403132709840974087a3849375a1a4718471a371437170319840))).map Grid.toRows)
private def box27686_14_gram174_run0 : Option (Grid 12) := box27686_14_gram174_run0Rows.map Grid.ofRows
private theorem box27686_14_gram174_run0_eq : (box27686_14_gram172_right.bind (run row27686Orientation.signs 26 0x9073a9409740b783b398879398739073a0515031974090735371403132709840974087a3849375a1a4718471a371437170319840)) = box27686_14_gram174_run0 := by decide +kernel

private theorem box27686_14_gram174_run : box27686_14_gram172_right.bind (run row27686Orientation.signs 26 0x9073a9409740b783b398879398739073a0515031974090735371403132709840974087a3849375a1a4718471a371437170319840) = box27686_14_gram174_run0 :=
  box27686_14_gram174_run0_eq

private def box27686_14_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram174_run0 0 0 1 10 (148617386513093) false).map Grid.toRows)
private def box27686_14_gram174_left : Option (Grid 12) := box27686_14_gram174_leftRows.map Grid.ofRows
private theorem box27686_14_gram174_left_eq : splitChild? row27686Orientation.signs box27686_14_gram174_run0 0 0 1 10 (148617386513093) false = box27686_14_gram174_left := by decide +kernel

private def box27686_14_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram174_run0 0 0 1 10 (148617386513093) true).map Grid.toRows)
private def box27686_14_gram174_right : Option (Grid 12) := box27686_14_gram174_rightRows.map Grid.ofRows
private theorem box27686_14_gram174_right_eq : splitChild? row27686Orientation.signs box27686_14_gram174_run0 0 0 1 10 (148617386513093) true = box27686_14_gram174_right := by decide +kernel

private def box27686_14_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram174_left.bind (run row27686Orientation.signs 32 0x105353b2b562b53250a1b28182a032a021a08130b3a9b19880a752b6b1a5b26591a4a094b2a38793a983ba739873b573a273527391738173217380735371a341a0417031a4903270a940b3a973a8b79497a387a3a98375a1a471a371a051a341))).map Grid.toRows)
private def box27686_14_gram175_run0 : Option (Grid 12) := box27686_14_gram175_run0Rows.map Grid.ofRows
private theorem box27686_14_gram175_run0_eq : (box27686_14_gram174_left.bind (run row27686Orientation.signs 32 0x105353b2b562b53250a1b28182a032a021a08130b3a9b19880a752b6b1a5b26591a4a094b2a38793a983ba739873b573a273527391738173217380735371a341a0417031a4903270a940b3a973a8b79497a387a3a98375a1a471a371a051a341)) = box27686_14_gram175_run0 := by decide +kernel

private def box27686_14_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram175_run0.bind (run row27686Orientation.signs 16 0x105353b2b562b53250a1b28182a032a021a08130b3a9b19880a752b6b1a5b265))).map Grid.toRows)
private def box27686_14_gram175_run32 : Option (Grid 12) := box27686_14_gram175_run32Rows.map Grid.ofRows
private theorem box27686_14_gram175_run32_eq : (box27686_14_gram175_run0.bind (run row27686Orientation.signs 16 0x105353b2b562b53250a1b28182a032a021a08130b3a9b19880a752b6b1a5b265)) = box27686_14_gram175_run32 := by decide +kernel

private theorem box27686_14_gram175_run : box27686_14_gram174_left.bind (run row27686Orientation.signs 48 0x105353b2b562b53250a1b28182a032a021a08130b3a9b19880a752b6b1a5b26591a4a094b2a38793a983ba739873b573a273527391738173217380735371a341a0417031a4903270a940b3a973a8b79497a387a3a98375a1a471a371a051a341) = box27686_14_gram175_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x105353b2b562b53250a1b28182a032a021a08130b3a9b19880a752b6b1a5b26591a4a094b2a38793a983ba739873b573a273527391738173217380735371a341a0417031a4903270a940b3a973a8b79497a387a3a98375a1a471a371a051a341 box27686_14_gram175_run0_eq (box27686_14_gram175_run32_eq)

def box27686_14_gram175 : Tree 12 := .close 48 0x105353b2b562b53250a1b28182a032a021a08130b3a9b19880a752b6b1a5b26591a4a094b2a38793a983ba739873b573a273527391738173217380735371a341a0417031a4903270a940b3a973a8b79497a387a3a98375a1a471a371a051a341
private theorem box27686_14_gram175_checked : box27686_14_gram175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram174_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram175_run (by decide +kernel)

private def box27686_14_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram174_right.bind (run row27686Orientation.signs 22 0xb265b573b273b753b3a9a9b8b7a8ba81a940b198b193b398b3759873b5735273a041b7a887a375a1a471a371))).map Grid.toRows)
private def box27686_14_gram176_run0 : Option (Grid 12) := box27686_14_gram176_run0Rows.map Grid.ofRows
private theorem box27686_14_gram176_run0_eq : (box27686_14_gram174_right.bind (run row27686Orientation.signs 22 0xb265b573b273b753b3a9a9b8b7a8ba81a940b198b193b398b3759873b5735273a041b7a887a375a1a471a371)) = box27686_14_gram176_run0 := by decide +kernel

private theorem box27686_14_gram176_run : box27686_14_gram174_right.bind (run row27686Orientation.signs 22 0xb265b573b273b753b3a9a9b8b7a8ba81a940b198b193b398b3759873b5735273a041b7a887a375a1a471a371) = box27686_14_gram176_run0 :=
  box27686_14_gram176_run0_eq

def box27686_14_gram176 : Tree 12 := .close 22 0xb265b573b273b753b3a9a9b8b7a8ba81a940b198b193b398b3759873b5735273a041b7a887a375a1a471a371
private theorem box27686_14_gram176_checked : box27686_14_gram176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram174_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram176_run (by decide +kernel)

def box27686_14_gram174 : Tree 12 := .split 26 0x9073a9409740b783b398879398739073a0515031974090735371403132709840974087a3849375a1a4718471a371437170319840 1 10 (148617386513093) box27686_14_gram175 box27686_14_gram176
private theorem box27686_14_gram174_checked : box27686_14_gram174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram172_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram174_run box27686_14_gram174_left_eq box27686_14_gram174_right_eq box27686_14_gram175_checked box27686_14_gram176_checked

def box27686_14_gram172 : Tree 12 := .split 26 0x84a7879384938091984084a787938493917390739840974084a78793849390738073809198714031974087a39173907343717031 1 7 (-125440880142128) box27686_14_gram173 box27686_14_gram174
private theorem box27686_14_gram172_checked : box27686_14_gram172.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram171_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram172_run box27686_14_gram172_left_eq box27686_14_gram172_right_eq box27686_14_gram173_checked box27686_14_gram174_checked

private def box27686_14_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram171_right.bind (run row27686Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box27686_14_gram177_run0 : Option (Grid 12) := box27686_14_gram177_run0Rows.map Grid.ofRows
private theorem box27686_14_gram177_run0_eq : (box27686_14_gram171_right.bind (run row27686Orientation.signs 1 0x87a3)) = box27686_14_gram177_run0 := by decide +kernel

private theorem box27686_14_gram177_run : box27686_14_gram171_right.bind (run row27686Orientation.signs 1 0x87a3) = box27686_14_gram177_run0 :=
  box27686_14_gram177_run0_eq

private def box27686_14_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram177_run0 0 0 1 7 (-125440880142128) false).map Grid.toRows)
private def box27686_14_gram177_left : Option (Grid 12) := box27686_14_gram177_leftRows.map Grid.ofRows
private theorem box27686_14_gram177_left_eq : splitChild? row27686Orientation.signs box27686_14_gram177_run0 0 0 1 7 (-125440880142128) false = box27686_14_gram177_left := by decide +kernel

private def box27686_14_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram177_run0 0 0 1 7 (-125440880142128) true).map Grid.toRows)
private def box27686_14_gram177_right : Option (Grid 12) := box27686_14_gram177_rightRows.map Grid.ofRows
private theorem box27686_14_gram177_right_eq : splitChild? row27686Orientation.signs box27686_14_gram177_run0 0 0 1 7 (-125440880142128) true = box27686_14_gram177_right := by decide +kernel

private def box27686_14_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram177_left.bind (run row27686Orientation.signs 32 0xb265527475b3b783b573b273b75342a0b3a9a9b8b7a8ba81b781b198b1938173a940b39887939873917390739840974084a787a38793a2735273a0739073a3414031987032709740807375a1a4715471537143717031))).map Grid.toRows)
private def box27686_14_gram178_run0 : Option (Grid 12) := box27686_14_gram178_run0Rows.map Grid.ofRows
private theorem box27686_14_gram178_run0_eq : (box27686_14_gram177_left.bind (run row27686Orientation.signs 32 0xb265527475b3b783b573b273b75342a0b3a9a9b8b7a8ba81b781b198b1938173a940b39887939873917390739840974084a787a38793a2735273a0739073a3414031987032709740807375a1a4715471537143717031)) = box27686_14_gram178_run0 := by decide +kernel

private def box27686_14_gram178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram178_run0.bind (run row27686Orientation.signs 11 0xb265527475b3b783b573b273b75342a0b3a9a9b8b7a8))).map Grid.toRows)
private def box27686_14_gram178_run32 : Option (Grid 12) := box27686_14_gram178_run32Rows.map Grid.ofRows
private theorem box27686_14_gram178_run32_eq : (box27686_14_gram178_run0.bind (run row27686Orientation.signs 11 0xb265527475b3b783b573b273b75342a0b3a9a9b8b7a8)) = box27686_14_gram178_run32 := by decide +kernel

private theorem box27686_14_gram178_run : box27686_14_gram177_left.bind (run row27686Orientation.signs 43 0xb265527475b3b783b573b273b75342a0b3a9a9b8b7a8ba81b781b198b1938173a940b39887939873917390739840974084a787a38793a2735273a0739073a3414031987032709740807375a1a4715471537143717031) = box27686_14_gram178_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xb265527475b3b783b573b273b75342a0b3a9a9b8b7a8ba81b781b198b1938173a940b39887939873917390739840974084a787a38793a2735273a0739073a3414031987032709740807375a1a4715471537143717031 box27686_14_gram178_run0_eq (box27686_14_gram178_run32_eq)

def box27686_14_gram178 : Tree 12 := .close 43 0xb265527475b3b783b573b273b75342a0b3a9a9b8b7a8ba81b781b198b1938173a940b39887939873917390739840974084a787a38793a2735273a0739073a3414031987032709740807375a1a4715471537143717031
private theorem box27686_14_gram178_checked : box27686_14_gram178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram177_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram178_run (by decide +kernel)

private def box27686_14_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram177_right.bind (run row27686Orientation.signs 20 0xb783b3988793987390739840974084a787a387938493a34140313270981080739143a47143717031))).map Grid.toRows)
private def box27686_14_gram179_run0 : Option (Grid 12) := box27686_14_gram179_run0Rows.map Grid.ofRows
private theorem box27686_14_gram179_run0_eq : (box27686_14_gram177_right.bind (run row27686Orientation.signs 20 0xb783b3988793987390739840974084a787a387938493a34140313270981080739143a47143717031)) = box27686_14_gram179_run0 := by decide +kernel

private theorem box27686_14_gram179_run : box27686_14_gram177_right.bind (run row27686Orientation.signs 20 0xb783b3988793987390739840974084a787a387938493a34140313270981080739143a47143717031) = box27686_14_gram179_run0 :=
  box27686_14_gram179_run0_eq

private def box27686_14_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram179_run0 0 0 1 10 (148617386513093) false).map Grid.toRows)
private def box27686_14_gram179_left : Option (Grid 12) := box27686_14_gram179_leftRows.map Grid.ofRows
private theorem box27686_14_gram179_left_eq : splitChild? row27686Orientation.signs box27686_14_gram179_run0 0 0 1 10 (148617386513093) false = box27686_14_gram179_left := by decide +kernel

private def box27686_14_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram179_run0 0 0 1 10 (148617386513093) true).map Grid.toRows)
private def box27686_14_gram179_right : Option (Grid 12) := box27686_14_gram179_rightRows.map Grid.ofRows
private theorem box27686_14_gram179_right_eq : splitChild? row27686Orientation.signs box27686_14_gram179_run0 0 0 1 10 (148617386513093) true = box27686_14_gram179_right := by decide +kernel

private def box27686_14_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram179_left.bind (run row27686Orientation.signs 11 0xa730a31070a973a890a4a094a983a073a471a371a341))).map Grid.toRows)
private def box27686_14_gram180_run0 : Option (Grid 12) := box27686_14_gram180_run0Rows.map Grid.ofRows
private theorem box27686_14_gram180_run0_eq : (box27686_14_gram179_left.bind (run row27686Orientation.signs 11 0xa730a31070a973a890a4a094a983a073a471a371a341)) = box27686_14_gram180_run0 := by decide +kernel

private theorem box27686_14_gram180_run : box27686_14_gram179_left.bind (run row27686Orientation.signs 11 0xa730a31070a973a890a4a094a983a073a471a371a341) = box27686_14_gram180_run0 :=
  box27686_14_gram180_run0_eq

def box27686_14_gram180 : Tree 12 := .close 11 0xa730a31070a973a890a4a094a983a073a471a371a341
private theorem box27686_14_gram180_checked : box27686_14_gram180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram179_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram180_run (by decide +kernel)

private def box27686_14_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram179_right.bind (run row27686Orientation.signs 23 0x52b6b2a3b573ba32b3a9b7a8b398b26587a3a9839873b573a341a940b7a887a3a273527375a1a471a051a341a041))).map Grid.toRows)
private def box27686_14_gram181_run0 : Option (Grid 12) := box27686_14_gram181_run0Rows.map Grid.ofRows
private theorem box27686_14_gram181_run0_eq : (box27686_14_gram179_right.bind (run row27686Orientation.signs 23 0x52b6b2a3b573ba32b3a9b7a8b398b26587a3a9839873b573a341a940b7a887a3a273527375a1a471a051a341a041)) = box27686_14_gram181_run0 := by decide +kernel

private theorem box27686_14_gram181_run : box27686_14_gram179_right.bind (run row27686Orientation.signs 23 0x52b6b2a3b573ba32b3a9b7a8b398b26587a3a9839873b573a341a940b7a887a3a273527375a1a471a051a341a041) = box27686_14_gram181_run0 :=
  box27686_14_gram181_run0_eq

def box27686_14_gram181 : Tree 12 := .close 23 0x52b6b2a3b573ba32b3a9b7a8b398b26587a3a9839873b573a341a940b7a887a3a273527375a1a471a051a341a041
private theorem box27686_14_gram181_checked : box27686_14_gram181.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram179_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram181_run (by decide +kernel)

def box27686_14_gram179 : Tree 12 := .split 20 0xb783b3988793987390739840974084a787a387938493a34140313270981080739143a47143717031 1 10 (148617386513093) box27686_14_gram180 box27686_14_gram181
private theorem box27686_14_gram179_checked : box27686_14_gram179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram177_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram179_run box27686_14_gram179_left_eq box27686_14_gram179_right_eq box27686_14_gram180_checked box27686_14_gram181_checked

def box27686_14_gram177 : Tree 12 := .split 1 0x87a3 1 7 (-125440880142128) box27686_14_gram178 box27686_14_gram179
private theorem box27686_14_gram177_checked : box27686_14_gram177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram171_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram177_run box27686_14_gram177_left_eq box27686_14_gram177_right_eq box27686_14_gram178_checked box27686_14_gram179_checked

def box27686_14_gram171 : Tree 12 := .split 5 0xa051a341507375a1a471 3 7 (3140040204500) box27686_14_gram172 box27686_14_gram177
private theorem box27686_14_gram171_checked : box27686_14_gram171.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram163_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram171_run box27686_14_gram171_left_eq box27686_14_gram171_right_eq box27686_14_gram172_checked box27686_14_gram177_checked

def box27686_14_gram163 : Tree 12 := .split 6 0x9740a9419741914343717031 1 10 (137029133327610) box27686_14_gram164 box27686_14_gram171
private theorem box27686_14_gram163_checked : box27686_14_gram163.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram153_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram163_run box27686_14_gram163_left_eq box27686_14_gram163_right_eq box27686_14_gram164_checked box27686_14_gram171_checked

def box27686_14_gram153 : Tree 12 := .split 0 0x0 1 7 (-137029133327611) box27686_14_gram154 box27686_14_gram163
theorem box27686_14_gram153_checked : box27686_14_gram153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram127_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram153_run box27686_14_gram153_left_eq box27686_14_gram153_right_eq box27686_14_gram154_checked box27686_14_gram163_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
