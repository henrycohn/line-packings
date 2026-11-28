module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

/-! # Gram checks for row 27686 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_11_gram147_run : box27686_11_gram129_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram129_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram129_right

private def box27686_11_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram129_right 0 0 1 7 (-136074157382388) false).map Grid.toRows)
private def box27686_11_gram147_left : Option (Grid 12) := box27686_11_gram147_leftRows.map Grid.ofRows
private theorem box27686_11_gram147_left_eq : splitChild? row27686Orientation.signs box27686_11_gram129_right 0 0 1 7 (-136074157382388) false = box27686_11_gram147_left := by decide +kernel

private def box27686_11_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram129_right 0 0 1 7 (-136074157382388) true).map Grid.toRows)
private def box27686_11_gram147_right : Option (Grid 12) := box27686_11_gram147_rightRows.map Grid.ofRows
private theorem box27686_11_gram147_right_eq : splitChild? row27686Orientation.signs box27686_11_gram129_right 0 0 1 7 (-136074157382388) true = box27686_11_gram147_right := by decide +kernel

private def box27686_11_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram147_left.bind (run row27686Orientation.signs 8 0x9740a9749574507375a1974175317031))).map Grid.toRows)
private def box27686_11_gram148_run0 : Option (Grid 12) := box27686_11_gram148_run0Rows.map Grid.ofRows
private theorem box27686_11_gram148_run0_eq : (box27686_11_gram147_left.bind (run row27686Orientation.signs 8 0x9740a9749574507375a1974175317031)) = box27686_11_gram148_run0 := by decide +kernel

private theorem box27686_11_gram148_run : box27686_11_gram147_left.bind (run row27686Orientation.signs 8 0x9740a9749574507375a1974175317031) = box27686_11_gram148_run0 :=
  box27686_11_gram148_run0_eq

private def box27686_11_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram148_run0 0 0 1 10 (136074157382387) false).map Grid.toRows)
private def box27686_11_gram148_left : Option (Grid 12) := box27686_11_gram148_leftRows.map Grid.ofRows
private theorem box27686_11_gram148_left_eq : splitChild? row27686Orientation.signs box27686_11_gram148_run0 0 0 1 10 (136074157382387) false = box27686_11_gram148_left := by decide +kernel

private def box27686_11_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram148_run0 0 0 1 10 (136074157382387) true).map Grid.toRows)
private def box27686_11_gram148_right : Option (Grid 12) := box27686_11_gram148_rightRows.map Grid.ofRows
private theorem box27686_11_gram148_right_eq : splitChild? row27686Orientation.signs box27686_11_gram148_run0 0 0 1 10 (136074157382387) true = box27686_11_gram148_right := by decide +kernel

private def box27686_11_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram148_left.bind (run row27686Orientation.signs 4 0xa341a041a471a051))).map Grid.toRows)
private def box27686_11_gram149_run0 : Option (Grid 12) := box27686_11_gram149_run0Rows.map Grid.ofRows
private theorem box27686_11_gram149_run0_eq : (box27686_11_gram148_left.bind (run row27686Orientation.signs 4 0xa341a041a471a051)) = box27686_11_gram149_run0 := by decide +kernel

private theorem box27686_11_gram149_run : box27686_11_gram148_left.bind (run row27686Orientation.signs 4 0xa341a041a471a051) = box27686_11_gram149_run0 :=
  box27686_11_gram149_run0_eq

private def box27686_11_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram149_run0 0 0 3 7 (1871769474066) false).map Grid.toRows)
private def box27686_11_gram149_left : Option (Grid 12) := box27686_11_gram149_leftRows.map Grid.ofRows
private theorem box27686_11_gram149_left_eq : splitChild? row27686Orientation.signs box27686_11_gram149_run0 0 0 3 7 (1871769474066) false = box27686_11_gram149_left := by decide +kernel

private def box27686_11_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram149_run0 0 0 3 7 (1871769474066) true).map Grid.toRows)
private def box27686_11_gram149_right : Option (Grid 12) := box27686_11_gram149_rightRows.map Grid.ofRows
private theorem box27686_11_gram149_right_eq : splitChild? row27686Orientation.signs box27686_11_gram149_run0 0 0 3 7 (1871769474066) true = box27686_11_gram149_right := by decide +kernel

private def box27686_11_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram149_left.bind (run row27686Orientation.signs 29 0x73a88793a341a490987087a38793a98380738091a341a4909870a940974087a3a983917390738073a3419870974087a380a39073a37143717031))).map Grid.toRows)
private def box27686_11_gram150_run0 : Option (Grid 12) := box27686_11_gram150_run0Rows.map Grid.ofRows
private theorem box27686_11_gram150_run0_eq : (box27686_11_gram149_left.bind (run row27686Orientation.signs 29 0x73a88793a341a490987087a38793a98380738091a341a4909870a940974087a3a983917390738073a3419870974087a380a39073a37143717031)) = box27686_11_gram150_run0 := by decide +kernel

private theorem box27686_11_gram150_run : box27686_11_gram149_left.bind (run row27686Orientation.signs 29 0x73a88793a341a490987087a38793a98380738091a341a4909870a940974087a3a983917390738073a3419870974087a380a39073a37143717031) = box27686_11_gram150_run0 :=
  box27686_11_gram150_run0_eq

def box27686_11_gram150 : Tree 12 := .close 29 0x73a88793a341a490987087a38793a98380738091a341a4909870a940974087a3a983917390738073a3419870974087a380a39073a37143717031
private theorem box27686_11_gram150_checked : box27686_11_gram150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram149_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram150_run (by decide +kernel)

private def box27686_11_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram149_right.bind (run row27686Orientation.signs 24 0x73a88793a341a4909870a94080a78793a983a073907380739870974087a390738073a3414031a37087a3a37143717031))).map Grid.toRows)
private def box27686_11_gram151_run0 : Option (Grid 12) := box27686_11_gram151_run0Rows.map Grid.ofRows
private theorem box27686_11_gram151_run0_eq : (box27686_11_gram149_right.bind (run row27686Orientation.signs 24 0x73a88793a341a4909870a94080a78793a983a073907380739870974087a390738073a3414031a37087a3a37143717031)) = box27686_11_gram151_run0 := by decide +kernel

private theorem box27686_11_gram151_run : box27686_11_gram149_right.bind (run row27686Orientation.signs 24 0x73a88793a341a4909870a94080a78793a983a073907380739870974087a390738073a3414031a37087a3a37143717031) = box27686_11_gram151_run0 :=
  box27686_11_gram151_run0_eq

def box27686_11_gram151 : Tree 12 := .close 24 0x73a88793a341a4909870a94080a78793a983a073907380739870974087a390738073a3414031a37087a3a37143717031
private theorem box27686_11_gram151_checked : box27686_11_gram151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram149_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram151_run (by decide +kernel)

def box27686_11_gram149 : Tree 12 := .split 4 0xa341a041a471a051 3 7 (1871769474066) box27686_11_gram150 box27686_11_gram151
private theorem box27686_11_gram149_checked : box27686_11_gram149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram148_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram149_run box27686_11_gram149_left_eq box27686_11_gram149_right_eq box27686_11_gram150_checked box27686_11_gram151_checked

private def box27686_11_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram148_right.bind (run row27686Orientation.signs 5 0x87a3a34175a1a471a051))).map Grid.toRows)
private def box27686_11_gram152_run0 : Option (Grid 12) := box27686_11_gram152_run0Rows.map Grid.ofRows
private theorem box27686_11_gram152_run0_eq : (box27686_11_gram148_right.bind (run row27686Orientation.signs 5 0x87a3a34175a1a471a051)) = box27686_11_gram152_run0 := by decide +kernel

private theorem box27686_11_gram152_run : box27686_11_gram148_right.bind (run row27686Orientation.signs 5 0x87a3a34175a1a471a051) = box27686_11_gram152_run0 :=
  box27686_11_gram152_run0_eq

private def box27686_11_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram152_run0 0 0 3 7 (1871769474066) false).map Grid.toRows)
private def box27686_11_gram152_left : Option (Grid 12) := box27686_11_gram152_leftRows.map Grid.ofRows
private theorem box27686_11_gram152_left_eq : splitChild? row27686Orientation.signs box27686_11_gram152_run0 0 0 3 7 (1871769474066) false = box27686_11_gram152_left := by decide +kernel

private def box27686_11_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram152_run0 0 0 3 7 (1871769474066) true).map Grid.toRows)
private def box27686_11_gram152_right : Option (Grid 12) := box27686_11_gram152_rightRows.map Grid.ofRows
private theorem box27686_11_gram152_right_eq : splitChild? row27686Orientation.signs box27686_11_gram152_run0 0 0 3 7 (1871769474066) true = box27686_11_gram152_right := by decide +kernel

private def box27686_11_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram152_left.bind (run row27686Orientation.signs 7 0x85a7879398709073807387a37031))).map Grid.toRows)
private def box27686_11_gram153_run0 : Option (Grid 12) := box27686_11_gram153_run0Rows.map Grid.ofRows
private theorem box27686_11_gram153_run0_eq : (box27686_11_gram152_left.bind (run row27686Orientation.signs 7 0x85a7879398709073807387a37031)) = box27686_11_gram153_run0 := by decide +kernel

private theorem box27686_11_gram153_run : box27686_11_gram152_left.bind (run row27686Orientation.signs 7 0x85a7879398709073807387a37031) = box27686_11_gram153_run0 :=
  box27686_11_gram153_run0_eq

private def box27686_11_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram153_run0 0 0 1 7 (-147729214248675) false).map Grid.toRows)
private def box27686_11_gram153_left : Option (Grid 12) := box27686_11_gram153_leftRows.map Grid.ofRows
private theorem box27686_11_gram153_left_eq : splitChild? row27686Orientation.signs box27686_11_gram153_run0 0 0 1 7 (-147729214248675) false = box27686_11_gram153_left := by decide +kernel

private def box27686_11_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram153_run0 0 0 1 7 (-147729214248675) true).map Grid.toRows)
private def box27686_11_gram153_right : Option (Grid 12) := box27686_11_gram153_rightRows.map Grid.ofRows
private theorem box27686_11_gram153_right_eq : splitChild? row27686Orientation.signs box27686_11_gram153_run0 0 0 1 7 (-147729214248675) true = box27686_11_gram153_right := by decide +kernel

private def box27686_11_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram153_left.bind (run row27686Orientation.signs 5 0x73a8a37575a153717531))).map Grid.toRows)
private def box27686_11_gram154_run0 : Option (Grid 12) := box27686_11_gram154_run0Rows.map Grid.ofRows
private theorem box27686_11_gram154_run0_eq : (box27686_11_gram153_left.bind (run row27686Orientation.signs 5 0x73a8a37575a153717531)) = box27686_11_gram154_run0 := by decide +kernel

private theorem box27686_11_gram154_run : box27686_11_gram153_left.bind (run row27686Orientation.signs 5 0x73a8a37575a153717531) = box27686_11_gram154_run0 :=
  box27686_11_gram154_run0_eq

def box27686_11_gram154 : Tree 12 := .close 5 0x73a8a37575a153717531
private theorem box27686_11_gram154_checked : box27686_11_gram154.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram153_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram154_run (by decide +kernel)

private def box27686_11_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram153_right.bind (run row27686Orientation.signs 32 0x95b6b58696a586a5a695a685a675a9839583758398738573985385b995b8b59887a39873b57395738573a940974095b8b7a8b398a38785a48793849398738573537140319870974087a375a1a4715471a37143717031))).map Grid.toRows)
private def box27686_11_gram155_run0 : Option (Grid 12) := box27686_11_gram155_run0Rows.map Grid.ofRows
private theorem box27686_11_gram155_run0_eq : (box27686_11_gram153_right.bind (run row27686Orientation.signs 32 0x95b6b58696a586a5a695a685a675a9839583758398738573985385b995b8b59887a39873b57395738573a940974095b8b7a8b398a38785a48793849398738573537140319870974087a375a1a4715471a37143717031)) = box27686_11_gram155_run0 := by decide +kernel

private def box27686_11_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram155_run0.bind (run row27686Orientation.signs 11 0x95b6b58696a586a5a695a685a675a983958375839873))).map Grid.toRows)
private def box27686_11_gram155_run32 : Option (Grid 12) := box27686_11_gram155_run32Rows.map Grid.ofRows
private theorem box27686_11_gram155_run32_eq : (box27686_11_gram155_run0.bind (run row27686Orientation.signs 11 0x95b6b58696a586a5a695a685a675a983958375839873)) = box27686_11_gram155_run32 := by decide +kernel

private theorem box27686_11_gram155_run : box27686_11_gram153_right.bind (run row27686Orientation.signs 43 0x95b6b58696a586a5a695a685a675a9839583758398738573985385b995b8b59887a39873b57395738573a940974095b8b7a8b398a38785a48793849398738573537140319870974087a375a1a4715471a37143717031) = box27686_11_gram155_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x95b6b58696a586a5a695a685a675a9839583758398738573985385b995b8b59887a39873b57395738573a940974095b8b7a8b398a38785a48793849398738573537140319870974087a375a1a4715471a37143717031 box27686_11_gram155_run0_eq (box27686_11_gram155_run32_eq)

def box27686_11_gram155 : Tree 12 := .close 43 0x95b6b58696a586a5a695a685a675a9839583758398738573985385b995b8b59887a39873b57395738573a940974095b8b7a8b398a38785a48793849398738573537140319870974087a375a1a4715471a37143717031
private theorem box27686_11_gram155_checked : box27686_11_gram155.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram153_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram155_run (by decide +kernel)

def box27686_11_gram153 : Tree 12 := .split 7 0x85a7879398709073807387a37031 1 7 (-147729214248675) box27686_11_gram154 box27686_11_gram155
private theorem box27686_11_gram153_checked : box27686_11_gram153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram152_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram153_run box27686_11_gram153_left_eq box27686_11_gram153_right_eq box27686_11_gram154_checked box27686_11_gram155_checked

private def box27686_11_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram152_right.bind (run row27686Orientation.signs 32 0x53a885a7a38787a5a37575a3879385735371753173a885a7a38787a38793a341a4909870a940974087a38793a983a0739073a351403198709740a37587a3907380735371437175317031))).map Grid.toRows)
private def box27686_11_gram156_run0 : Option (Grid 12) := box27686_11_gram156_run0Rows.map Grid.ofRows
private theorem box27686_11_gram156_run0_eq : (box27686_11_gram152_right.bind (run row27686Orientation.signs 32 0x53a885a7a38787a5a37575a3879385735371753173a885a7a38787a38793a341a4909870a940974087a38793a983a0739073a351403198709740a37587a3907380735371437175317031)) = box27686_11_gram156_run0 := by decide +kernel

private def box27686_11_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram156_run0.bind (run row27686Orientation.signs 5 0x53a885a7a38787a5a375))).map Grid.toRows)
private def box27686_11_gram156_run32 : Option (Grid 12) := box27686_11_gram156_run32Rows.map Grid.ofRows
private theorem box27686_11_gram156_run32_eq : (box27686_11_gram156_run0.bind (run row27686Orientation.signs 5 0x53a885a7a38787a5a375)) = box27686_11_gram156_run32 := by decide +kernel

private theorem box27686_11_gram156_run : box27686_11_gram152_right.bind (run row27686Orientation.signs 37 0x53a885a7a38787a5a37575a3879385735371753173a885a7a38787a38793a341a4909870a940974087a38793a983a0739073a351403198709740a37587a3907380735371437175317031) = box27686_11_gram156_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x53a885a7a38787a5a37575a3879385735371753173a885a7a38787a38793a341a4909870a940974087a38793a983a0739073a351403198709740a37587a3907380735371437175317031 box27686_11_gram156_run0_eq (box27686_11_gram156_run32_eq)

def box27686_11_gram156 : Tree 12 := .close 37 0x53a885a7a38787a5a37575a3879385735371753173a885a7a38787a38793a341a4909870a940974087a38793a983a0739073a351403198709740a37587a3907380735371437175317031
private theorem box27686_11_gram156_checked : box27686_11_gram156.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram152_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram156_run (by decide +kernel)

def box27686_11_gram152 : Tree 12 := .split 5 0x87a3a34175a1a471a051 3 7 (1871769474066) box27686_11_gram153 box27686_11_gram156
private theorem box27686_11_gram152_checked : box27686_11_gram152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram148_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram152_run box27686_11_gram152_left_eq box27686_11_gram152_right_eq box27686_11_gram153_checked box27686_11_gram156_checked

def box27686_11_gram148 : Tree 12 := .split 8 0x9740a9749574507375a1974175317031 1 10 (136074157382387) box27686_11_gram149 box27686_11_gram152
private theorem box27686_11_gram148_checked : box27686_11_gram148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram147_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram148_run box27686_11_gram148_left_eq box27686_11_gram148_right_eq box27686_11_gram149_checked box27686_11_gram152_checked

private def box27686_11_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram147_right.bind (run row27686Orientation.signs 4 0xa941974140314371))).map Grid.toRows)
private def box27686_11_gram157_run0 : Option (Grid 12) := box27686_11_gram157_run0Rows.map Grid.ofRows
private theorem box27686_11_gram157_run0_eq : (box27686_11_gram147_right.bind (run row27686Orientation.signs 4 0xa941974140314371)) = box27686_11_gram157_run0 := by decide +kernel

private theorem box27686_11_gram157_run : box27686_11_gram147_right.bind (run row27686Orientation.signs 4 0xa941974140314371) = box27686_11_gram157_run0 :=
  box27686_11_gram157_run0_eq

private def box27686_11_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram157_run0 0 0 1 10 (136074157382387) false).map Grid.toRows)
private def box27686_11_gram157_left : Option (Grid 12) := box27686_11_gram157_leftRows.map Grid.ofRows
private theorem box27686_11_gram157_left_eq : splitChild? row27686Orientation.signs box27686_11_gram157_run0 0 0 1 10 (136074157382387) false = box27686_11_gram157_left := by decide +kernel

private def box27686_11_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram157_run0 0 0 1 10 (136074157382387) true).map Grid.toRows)
private def box27686_11_gram157_right : Option (Grid 12) := box27686_11_gram157_rightRows.map Grid.ofRows
private theorem box27686_11_gram157_right_eq : splitChild? row27686Orientation.signs box27686_11_gram157_run0 0 0 1 10 (136074157382387) true = box27686_11_gram157_right := by decide +kernel

private def box27686_11_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram157_left.bind (run row27686Orientation.signs 5 0xa051a341504154a1a471))).map Grid.toRows)
private def box27686_11_gram158_run0 : Option (Grid 12) := box27686_11_gram158_run0Rows.map Grid.ofRows
private theorem box27686_11_gram158_run0_eq : (box27686_11_gram157_left.bind (run row27686Orientation.signs 5 0xa051a341504154a1a471)) = box27686_11_gram158_run0 := by decide +kernel

private theorem box27686_11_gram158_run : box27686_11_gram157_left.bind (run row27686Orientation.signs 5 0xa051a341504154a1a471) = box27686_11_gram158_run0 :=
  box27686_11_gram158_run0_eq

private def box27686_11_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram158_run0 0 0 3 7 (1871769474066) false).map Grid.toRows)
private def box27686_11_gram158_left : Option (Grid 12) := box27686_11_gram158_leftRows.map Grid.ofRows
private theorem box27686_11_gram158_left_eq : splitChild? row27686Orientation.signs box27686_11_gram158_run0 0 0 3 7 (1871769474066) false = box27686_11_gram158_left := by decide +kernel

private def box27686_11_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram158_run0 0 0 3 7 (1871769474066) true).map Grid.toRows)
private def box27686_11_gram158_right : Option (Grid 12) := box27686_11_gram158_rightRows.map Grid.ofRows
private theorem box27686_11_gram158_right_eq : splitChild? row27686Orientation.signs box27686_11_gram158_run0 0 0 3 7 (1871769474066) true = box27686_11_gram158_right := by decide +kernel

private def box27686_11_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram158_left.bind (run row27686Orientation.signs 32 0x73a88793984073a884a787a3879384938073a341a490984084a787a387938493a9838073a341a490984084a787a387938493a983a341a49098408493a98398408091847184a787938493a940984084a7879384939840974084a78793849391739073984084a787938493807380919871974087a391739073a341a04140319740a37143717031))).map Grid.toRows)
private def box27686_11_gram159_run0 : Option (Grid 12) := box27686_11_gram159_run0Rows.map Grid.ofRows
private theorem box27686_11_gram159_run0_eq : (box27686_11_gram158_left.bind (run row27686Orientation.signs 32 0x73a88793984073a884a787a3879384938073a341a490984084a787a387938493a9838073a341a490984084a787a387938493a983a341a49098408493a98398408091847184a787938493a940984084a7879384939840974084a78793849391739073984084a787938493807380919871974087a391739073a341a04140319740a37143717031)) = box27686_11_gram159_run0 := by decide +kernel

private def box27686_11_gram159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram159_run0.bind (run row27686Orientation.signs 32 0x73a88793984073a884a787a3879384938073a341a490984084a787a387938493a9838073a341a490984084a787a387938493a983a341a49098408493a98398408091847184a7))).map Grid.toRows)
private def box27686_11_gram159_run32 : Option (Grid 12) := box27686_11_gram159_run32Rows.map Grid.ofRows
private theorem box27686_11_gram159_run32_eq : (box27686_11_gram159_run0.bind (run row27686Orientation.signs 32 0x73a88793984073a884a787a3879384938073a341a490984084a787a387938493a9838073a341a490984084a787a387938493a983a341a49098408493a98398408091847184a7)) = box27686_11_gram159_run32 := by decide +kernel

private def box27686_11_gram159_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram159_run32.bind (run row27686Orientation.signs 3 0x73a887939840))).map Grid.toRows)
private def box27686_11_gram159_run64 : Option (Grid 12) := box27686_11_gram159_run64Rows.map Grid.ofRows
private theorem box27686_11_gram159_run64_eq : (box27686_11_gram159_run32.bind (run row27686Orientation.signs 3 0x73a887939840)) = box27686_11_gram159_run64 := by decide +kernel

private theorem box27686_11_gram159_run : box27686_11_gram158_left.bind (run row27686Orientation.signs 67 0x73a88793984073a884a787a3879384938073a341a490984084a787a387938493a9838073a341a490984084a787a387938493a983a341a49098408493a98398408091847184a787938493a940984084a7879384939840974084a78793849391739073984084a787938493807380919871974087a391739073a341a04140319740a37143717031) = box27686_11_gram159_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x73a88793984073a884a787a3879384938073a341a490984084a787a387938493a9838073a341a490984084a787a387938493a983a341a49098408493a98398408091847184a787938493a940984084a7879384939840974084a78793849391739073984084a787938493807380919871974087a391739073a341a04140319740a37143717031 box27686_11_gram159_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x73a88793984073a884a787a3879384938073a341a490984084a787a387938493a9838073a341a490984084a787a387938493a983a341a49098408493a98398408091847184a7 box27686_11_gram159_run32_eq (box27686_11_gram159_run64_eq))

def box27686_11_gram159 : Tree 12 := .close 67 0x73a88793984073a884a787a3879384938073a341a490984084a787a387938493a9838073a341a490984084a787a387938493a983a341a49098408493a98398408091847184a787938493a940984084a7879384939840974084a78793849391739073984084a787938493807380919871974087a391739073a341a04140319740a37143717031
private theorem box27686_11_gram159_checked : box27686_11_gram159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram158_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram159_run (by decide +kernel)

private def box27686_11_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram158_right.bind (run row27686Orientation.signs 5 0x9173974087a3a3717031))).map Grid.toRows)
private def box27686_11_gram160_run0 : Option (Grid 12) := box27686_11_gram160_run0Rows.map Grid.ofRows
private theorem box27686_11_gram160_run0_eq : (box27686_11_gram158_right.bind (run row27686Orientation.signs 5 0x9173974087a3a3717031)) = box27686_11_gram160_run0 := by decide +kernel

private theorem box27686_11_gram160_run : box27686_11_gram158_right.bind (run row27686Orientation.signs 5 0x9173974087a3a3717031) = box27686_11_gram160_run0 :=
  box27686_11_gram160_run0_eq

private def box27686_11_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram160_run0 0 0 1 7 (-124419100516101) false).map Grid.toRows)
private def box27686_11_gram160_left : Option (Grid 12) := box27686_11_gram160_leftRows.map Grid.ofRows
private theorem box27686_11_gram160_left_eq : splitChild? row27686Orientation.signs box27686_11_gram160_run0 0 0 1 7 (-124419100516101) false = box27686_11_gram160_left := by decide +kernel

private def box27686_11_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram160_run0 0 0 1 7 (-124419100516101) true).map Grid.toRows)
private def box27686_11_gram160_right : Option (Grid 12) := box27686_11_gram160_rightRows.map Grid.ofRows
private theorem box27686_11_gram160_right_eq : splitChild? row27686Orientation.signs box27686_11_gram160_run0 0 0 1 7 (-124419100516101) true = box27686_11_gram160_right := by decide +kernel

private def box27686_11_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram160_left.bind (run row27686Orientation.signs 15 0xa98398739871a341a490a94087a3a983a07390739871a471a37143717031))).map Grid.toRows)
private def box27686_11_gram161_run0 : Option (Grid 12) := box27686_11_gram161_run0Rows.map Grid.ofRows
private theorem box27686_11_gram161_run0_eq : (box27686_11_gram160_left.bind (run row27686Orientation.signs 15 0xa98398739871a341a490a94087a3a983a07390739871a471a37143717031)) = box27686_11_gram161_run0 := by decide +kernel

private theorem box27686_11_gram161_run : box27686_11_gram160_left.bind (run row27686Orientation.signs 15 0xa98398739871a341a490a94087a3a983a07390739871a471a37143717031) = box27686_11_gram161_run0 :=
  box27686_11_gram161_run0_eq

def box27686_11_gram161 : Tree 12 := .close 15 0xa98398739871a341a490a94087a3a983a07390739871a471a37143717031
private theorem box27686_11_gram161_checked : box27686_11_gram161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram160_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram161_run (by decide +kernel)

private def box27686_11_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram160_right.bind (run row27686Orientation.signs 15 0xa094a0848493a98398738073981087a380a39173a073a471a37143717031))).map Grid.toRows)
private def box27686_11_gram162_run0 : Option (Grid 12) := box27686_11_gram162_run0Rows.map Grid.ofRows
private theorem box27686_11_gram162_run0_eq : (box27686_11_gram160_right.bind (run row27686Orientation.signs 15 0xa094a0848493a98398738073981087a380a39173a073a471a37143717031)) = box27686_11_gram162_run0 := by decide +kernel

private theorem box27686_11_gram162_run : box27686_11_gram160_right.bind (run row27686Orientation.signs 15 0xa094a0848493a98398738073981087a380a39173a073a471a37143717031) = box27686_11_gram162_run0 :=
  box27686_11_gram162_run0_eq

def box27686_11_gram162 : Tree 12 := .close 15 0xa094a0848493a98398738073981087a380a39173a073a471a37143717031
private theorem box27686_11_gram162_checked : box27686_11_gram162.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram160_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram162_run (by decide +kernel)

def box27686_11_gram160 : Tree 12 := .split 5 0x9173974087a3a3717031 1 7 (-124419100516101) box27686_11_gram161 box27686_11_gram162
private theorem box27686_11_gram160_checked : box27686_11_gram160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram158_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram160_run box27686_11_gram160_left_eq box27686_11_gram160_right_eq box27686_11_gram161_checked box27686_11_gram162_checked

def box27686_11_gram158 : Tree 12 := .split 5 0xa051a341504154a1a471 3 7 (1871769474066) box27686_11_gram159 box27686_11_gram160
private theorem box27686_11_gram158_checked : box27686_11_gram158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram157_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram158_run box27686_11_gram158_left_eq box27686_11_gram158_right_eq box27686_11_gram159_checked box27686_11_gram160_checked

private def box27686_11_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram157_right.bind (run row27686Orientation.signs 2 0xa341a471))).map Grid.toRows)
private def box27686_11_gram163_run0 : Option (Grid 12) := box27686_11_gram163_run0Rows.map Grid.ofRows
private theorem box27686_11_gram163_run0_eq : (box27686_11_gram157_right.bind (run row27686Orientation.signs 2 0xa341a471)) = box27686_11_gram163_run0 := by decide +kernel

private theorem box27686_11_gram163_run : box27686_11_gram157_right.bind (run row27686Orientation.signs 2 0xa341a471) = box27686_11_gram163_run0 :=
  box27686_11_gram163_run0_eq

private def box27686_11_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram163_run0 0 0 3 7 (1871769474066) false).map Grid.toRows)
private def box27686_11_gram163_left : Option (Grid 12) := box27686_11_gram163_leftRows.map Grid.ofRows
private theorem box27686_11_gram163_left_eq : splitChild? row27686Orientation.signs box27686_11_gram163_run0 0 0 3 7 (1871769474066) false = box27686_11_gram163_left := by decide +kernel

private def box27686_11_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram163_run0 0 0 3 7 (1871769474066) true).map Grid.toRows)
private def box27686_11_gram163_right : Option (Grid 12) := box27686_11_gram163_rightRows.map Grid.ofRows
private theorem box27686_11_gram163_right_eq : splitChild? row27686Orientation.signs box27686_11_gram163_run0 0 0 3 7 (1871769474066) true = box27686_11_gram163_right := by decide +kernel

private def box27686_11_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram163_left.bind (run row27686Orientation.signs 12 0x84a7879384939073807398719740914087a3914343717031))).map Grid.toRows)
private def box27686_11_gram164_run0 : Option (Grid 12) := box27686_11_gram164_run0Rows.map Grid.ofRows
private theorem box27686_11_gram164_run0_eq : (box27686_11_gram163_left.bind (run row27686Orientation.signs 12 0x84a7879384939073807398719740914087a3914343717031)) = box27686_11_gram164_run0 := by decide +kernel

private theorem box27686_11_gram164_run : box27686_11_gram163_left.bind (run row27686Orientation.signs 12 0x84a7879384939073807398719740914087a3914343717031) = box27686_11_gram164_run0 :=
  box27686_11_gram164_run0_eq

private def box27686_11_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram164_run0 0 0 1 7 (-124419100516101) false).map Grid.toRows)
private def box27686_11_gram164_left : Option (Grid 12) := box27686_11_gram164_leftRows.map Grid.ofRows
private theorem box27686_11_gram164_left_eq : splitChild? row27686Orientation.signs box27686_11_gram164_run0 0 0 1 7 (-124419100516101) false = box27686_11_gram164_left := by decide +kernel

private def box27686_11_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram164_run0 0 0 1 7 (-124419100516101) true).map Grid.toRows)
private def box27686_11_gram164_right : Option (Grid 12) := box27686_11_gram164_rightRows.map Grid.ofRows
private theorem box27686_11_gram164_right_eq : splitChild? row27686Orientation.signs box27686_11_gram164_run0 0 0 1 7 (-124419100516101) true = box27686_11_gram164_right := by decide +kernel

private def box27686_11_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram164_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b781b3a9a9b8b7a8ba81a940b198b193917381739073a0519740b3988793987352735371a041403132709840974084a787a38793849390738073507375a1a471a371437170319840))).map Grid.toRows)
private def box27686_11_gram165_run0 : Option (Grid 12) := box27686_11_gram165_run0Rows.map Grid.ofRows
private theorem box27686_11_gram165_run0_eq : (box27686_11_gram164_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b781b3a9a9b8b7a8ba81a940b198b193917381739073a0519740b3988793987352735371a041403132709840974084a787a38793849390738073507375a1a471a371437170319840)) = box27686_11_gram165_run0 := by decide +kernel

private def box27686_11_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram165_run0.bind (run row27686Orientation.signs 8 0xb265b573b273b753b781b3a9a9b8b7a8))).map Grid.toRows)
private def box27686_11_gram165_run32 : Option (Grid 12) := box27686_11_gram165_run32Rows.map Grid.ofRows
private theorem box27686_11_gram165_run32_eq : (box27686_11_gram165_run0.bind (run row27686Orientation.signs 8 0xb265b573b273b753b781b3a9a9b8b7a8)) = box27686_11_gram165_run32 := by decide +kernel

private theorem box27686_11_gram165_run : box27686_11_gram164_left.bind (run row27686Orientation.signs 40 0xb265b573b273b753b781b3a9a9b8b7a8ba81a940b198b193917381739073a0519740b3988793987352735371a041403132709840974084a787a38793849390738073507375a1a471a371437170319840) = box27686_11_gram165_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xb265b573b273b753b781b3a9a9b8b7a8ba81a940b198b193917381739073a0519740b3988793987352735371a041403132709840974084a787a38793849390738073507375a1a471a371437170319840 box27686_11_gram165_run0_eq (box27686_11_gram165_run32_eq)

def box27686_11_gram165 : Tree 12 := .close 40 0xb265b573b273b753b781b3a9a9b8b7a8ba81a940b198b193917381739073a0519740b3988793987352735371a041403132709840974084a787a38793849390738073507375a1a471a371437170319840
private theorem box27686_11_gram165_checked : box27686_11_gram165.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram164_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram165_run (by decide +kernel)

private def box27686_11_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram164_right.bind (run row27686Orientation.signs 18 0xb193b783b398879398739173974040313270984087a3849380738471a371437170319840))).map Grid.toRows)
private def box27686_11_gram166_run0 : Option (Grid 12) := box27686_11_gram166_run0Rows.map Grid.ofRows
private theorem box27686_11_gram166_run0_eq : (box27686_11_gram164_right.bind (run row27686Orientation.signs 18 0xb193b783b398879398739173974040313270984087a3849380738471a371437170319840)) = box27686_11_gram166_run0 := by decide +kernel

private theorem box27686_11_gram166_run : box27686_11_gram164_right.bind (run row27686Orientation.signs 18 0xb193b783b398879398739173974040313270984087a3849380738471a371437170319840) = box27686_11_gram166_run0 :=
  box27686_11_gram166_run0_eq

private def box27686_11_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram166_run0 0 0 1 10 (147729214248674) false).map Grid.toRows)
private def box27686_11_gram166_left : Option (Grid 12) := box27686_11_gram166_leftRows.map Grid.ofRows
private theorem box27686_11_gram166_left_eq : splitChild? row27686Orientation.signs box27686_11_gram166_run0 0 0 1 10 (147729214248674) false = box27686_11_gram166_left := by decide +kernel

private def box27686_11_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram166_run0 0 0 1 10 (147729214248674) true).map Grid.toRows)
private def box27686_11_gram166_right : Option (Grid 12) := box27686_11_gram166_rightRows.map Grid.ofRows
private theorem box27686_11_gram166_right_eq : splitChild? row27686Orientation.signs box27686_11_gram166_run0 0 0 1 10 (147729214248674) true = box27686_11_gram166_right := by decide +kernel

private def box27686_11_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram166_left.bind (run row27686Orientation.signs 2 0x73a8a371))).map Grid.toRows)
private def box27686_11_gram167_run0 : Option (Grid 12) := box27686_11_gram167_run0Rows.map Grid.ofRows
private theorem box27686_11_gram167_run0_eq : (box27686_11_gram166_left.bind (run row27686Orientation.signs 2 0x73a8a371)) = box27686_11_gram167_run0 := by decide +kernel

private theorem box27686_11_gram167_run : box27686_11_gram166_left.bind (run row27686Orientation.signs 2 0x73a8a371) = box27686_11_gram167_run0 :=
  box27686_11_gram167_run0_eq

def box27686_11_gram167 : Tree 12 := .close 2 0x73a8a371
private theorem box27686_11_gram167_checked : box27686_11_gram167.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram166_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram167_run (by decide +kernel)

private def box27686_11_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram166_right.bind (run row27686Orientation.signs 32 0xb253b562b532b3a9a9b8b2a852b6b265b2a3b5738273ba32b732b781a940b398b198b375b26587a39873b573a27352735371a341a041b7a887a375a1ba81a471a371a051))).map Grid.toRows)
private def box27686_11_gram168_run0 : Option (Grid 12) := box27686_11_gram168_run0Rows.map Grid.ofRows
private theorem box27686_11_gram168_run0_eq : (box27686_11_gram166_right.bind (run row27686Orientation.signs 32 0xb253b562b532b3a9a9b8b2a852b6b265b2a3b5738273ba32b732b781a940b398b198b375b26587a39873b573a27352735371a341a041b7a887a375a1ba81a471a371a051)) = box27686_11_gram168_run0 := by decide +kernel

private def box27686_11_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram168_run0.bind (run row27686Orientation.signs 2 0xb253b562))).map Grid.toRows)
private def box27686_11_gram168_run32 : Option (Grid 12) := box27686_11_gram168_run32Rows.map Grid.ofRows
private theorem box27686_11_gram168_run32_eq : (box27686_11_gram168_run0.bind (run row27686Orientation.signs 2 0xb253b562)) = box27686_11_gram168_run32 := by decide +kernel

private theorem box27686_11_gram168_run : box27686_11_gram166_right.bind (run row27686Orientation.signs 34 0xb253b562b532b3a9a9b8b2a852b6b265b2a3b5738273ba32b732b781a940b398b198b375b26587a39873b573a27352735371a341a041b7a887a375a1ba81a471a371a051) = box27686_11_gram168_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xb253b562b532b3a9a9b8b2a852b6b265b2a3b5738273ba32b732b781a940b398b198b375b26587a39873b573a27352735371a341a041b7a887a375a1ba81a471a371a051 box27686_11_gram168_run0_eq (box27686_11_gram168_run32_eq)

def box27686_11_gram168 : Tree 12 := .close 34 0xb253b562b532b3a9a9b8b2a852b6b265b2a3b5738273ba32b732b781a940b398b198b375b26587a39873b573a27352735371a341a041b7a887a375a1ba81a471a371a051
private theorem box27686_11_gram168_checked : box27686_11_gram168.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram166_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram168_run (by decide +kernel)

def box27686_11_gram166 : Tree 12 := .split 18 0xb193b783b398879398739173974040313270984087a3849380738471a371437170319840 1 10 (147729214248674) box27686_11_gram167 box27686_11_gram168
private theorem box27686_11_gram166_checked : box27686_11_gram166.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram164_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram166_run box27686_11_gram166_left_eq box27686_11_gram166_right_eq box27686_11_gram167_checked box27686_11_gram168_checked

def box27686_11_gram164 : Tree 12 := .split 12 0x84a7879384939073807398719740914087a3914343717031 1 7 (-124419100516101) box27686_11_gram165 box27686_11_gram166
private theorem box27686_11_gram164_checked : box27686_11_gram164.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram163_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram164_run box27686_11_gram164_left_eq box27686_11_gram164_right_eq box27686_11_gram165_checked box27686_11_gram166_checked

private def box27686_11_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram163_right.bind (run row27686Orientation.signs 12 0x84a787938493809198719740917390738073974087a37031))).map Grid.toRows)
private def box27686_11_gram169_run0 : Option (Grid 12) := box27686_11_gram169_run0Rows.map Grid.ofRows
private theorem box27686_11_gram169_run0_eq : (box27686_11_gram163_right.bind (run row27686Orientation.signs 12 0x84a787938493809198719740917390738073974087a37031)) = box27686_11_gram169_run0 := by decide +kernel

private theorem box27686_11_gram169_run : box27686_11_gram163_right.bind (run row27686Orientation.signs 12 0x84a787938493809198719740917390738073974087a37031) = box27686_11_gram169_run0 :=
  box27686_11_gram169_run0_eq

private def box27686_11_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram169_run0 0 0 1 7 (-124419100516101) false).map Grid.toRows)
private def box27686_11_gram169_left : Option (Grid 12) := box27686_11_gram169_leftRows.map Grid.ofRows
private theorem box27686_11_gram169_left_eq : splitChild? row27686Orientation.signs box27686_11_gram169_run0 0 0 1 7 (-124419100516101) false = box27686_11_gram169_left := by decide +kernel

private def box27686_11_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram169_run0 0 0 1 7 (-124419100516101) true).map Grid.toRows)
private def box27686_11_gram169_right : Option (Grid 12) := box27686_11_gram169_rightRows.map Grid.ofRows
private theorem box27686_11_gram169_right_eq : splitChild? row27686Orientation.signs box27686_11_gram169_run0 0 0 1 7 (-124419100516101) true = box27686_11_gram169_right := by decide +kernel

private def box27686_11_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram169_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b781b3a9a9b8b7a8b198a3878173ba81a940b1988793b193987391739073a0519740b39898735273403132709840974084a787a38793849390738073507375a1a471a3714371753170319840))).map Grid.toRows)
private def box27686_11_gram170_run0 : Option (Grid 12) := box27686_11_gram170_run0Rows.map Grid.ofRows
private theorem box27686_11_gram170_run0_eq : (box27686_11_gram169_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b781b3a9a9b8b7a8b198a3878173ba81a940b1988793b193987391739073a0519740b39898735273403132709840974084a787a38793849390738073507375a1a471a3714371753170319840)) = box27686_11_gram170_run0 := by decide +kernel

private def box27686_11_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram170_run0.bind (run row27686Orientation.signs 10 0xb265b573b273b753b781b3a9a9b8b7a8b198a387))).map Grid.toRows)
private def box27686_11_gram170_run32 : Option (Grid 12) := box27686_11_gram170_run32Rows.map Grid.ofRows
private theorem box27686_11_gram170_run32_eq : (box27686_11_gram170_run0.bind (run row27686Orientation.signs 10 0xb265b573b273b753b781b3a9a9b8b7a8b198a387)) = box27686_11_gram170_run32 := by decide +kernel

private theorem box27686_11_gram170_run : box27686_11_gram169_left.bind (run row27686Orientation.signs 42 0xb265b573b273b753b781b3a9a9b8b7a8b198a3878173ba81a940b1988793b193987391739073a0519740b39898735273403132709840974084a787a38793849390738073507375a1a471a3714371753170319840) = box27686_11_gram170_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xb265b573b273b753b781b3a9a9b8b7a8b198a3878173ba81a940b1988793b193987391739073a0519740b39898735273403132709840974084a787a38793849390738073507375a1a471a3714371753170319840 box27686_11_gram170_run0_eq (box27686_11_gram170_run32_eq)

def box27686_11_gram170 : Tree 12 := .close 42 0xb265b573b273b753b781b3a9a9b8b7a8b198a3878173ba81a940b1988793b193987391739073a0519740b39898735273403132709840974084a787a38793849390738073507375a1a471a3714371753170319840
private theorem box27686_11_gram170_checked : box27686_11_gram170.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram169_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram170_run (by decide +kernel)

private def box27686_11_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram169_right.bind (run row27686Orientation.signs 18 0x8793403132709840974084a787a387938493b193a07390738073a471a371437170319840))).map Grid.toRows)
private def box27686_11_gram171_run0 : Option (Grid 12) := box27686_11_gram171_run0Rows.map Grid.ofRows
private theorem box27686_11_gram171_run0_eq : (box27686_11_gram169_right.bind (run row27686Orientation.signs 18 0x8793403132709840974084a787a387938493b193a07390738073a471a371437170319840)) = box27686_11_gram171_run0 := by decide +kernel

private theorem box27686_11_gram171_run : box27686_11_gram169_right.bind (run row27686Orientation.signs 18 0x8793403132709840974084a787a387938493b193a07390738073a471a371437170319840) = box27686_11_gram171_run0 :=
  box27686_11_gram171_run0_eq

private def box27686_11_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram171_run0 0 0 1 10 (147729214248674) false).map Grid.toRows)
private def box27686_11_gram171_left : Option (Grid 12) := box27686_11_gram171_leftRows.map Grid.ofRows
private theorem box27686_11_gram171_left_eq : splitChild? row27686Orientation.signs box27686_11_gram171_run0 0 0 1 10 (147729214248674) false = box27686_11_gram171_left := by decide +kernel

private def box27686_11_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram171_run0 0 0 1 10 (147729214248674) true).map Grid.toRows)
private def box27686_11_gram171_right : Option (Grid 12) := box27686_11_gram171_rightRows.map Grid.ofRows
private theorem box27686_11_gram171_right_eq : splitChild? row27686Orientation.signs box27686_11_gram171_run0 0 0 1 10 (147729214248674) true = box27686_11_gram171_right := by decide +kernel

private def box27686_11_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram171_left.bind (run row27686Orientation.signs 6 0xa094a983a073a471a371a341))).map Grid.toRows)
private def box27686_11_gram172_run0 : Option (Grid 12) := box27686_11_gram172_run0Rows.map Grid.ofRows
private theorem box27686_11_gram172_run0_eq : (box27686_11_gram171_left.bind (run row27686Orientation.signs 6 0xa094a983a073a471a371a341)) = box27686_11_gram172_run0 := by decide +kernel

private theorem box27686_11_gram172_run : box27686_11_gram171_left.bind (run row27686Orientation.signs 6 0xa094a983a073a471a371a341) = box27686_11_gram172_run0 :=
  box27686_11_gram172_run0_eq

def box27686_11_gram172 : Tree 12 := .close 6 0xa094a983a073a471a371a341
private theorem box27686_11_gram172_checked : box27686_11_gram172.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram171_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram172_run (by decide +kernel)

private def box27686_11_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram171_right.bind (run row27686Orientation.signs 18 0x52b6b2a3b573b781b3a9b398a9839873a341a940b7a887a3a273527375a1a471a341a041))).map Grid.toRows)
private def box27686_11_gram173_run0 : Option (Grid 12) := box27686_11_gram173_run0Rows.map Grid.ofRows
private theorem box27686_11_gram173_run0_eq : (box27686_11_gram171_right.bind (run row27686Orientation.signs 18 0x52b6b2a3b573b781b3a9b398a9839873a341a940b7a887a3a273527375a1a471a341a041)) = box27686_11_gram173_run0 := by decide +kernel

private theorem box27686_11_gram173_run : box27686_11_gram171_right.bind (run row27686Orientation.signs 18 0x52b6b2a3b573b781b3a9b398a9839873a341a940b7a887a3a273527375a1a471a341a041) = box27686_11_gram173_run0 :=
  box27686_11_gram173_run0_eq

def box27686_11_gram173 : Tree 12 := .close 18 0x52b6b2a3b573b781b3a9b398a9839873a341a940b7a887a3a273527375a1a471a341a041
private theorem box27686_11_gram173_checked : box27686_11_gram173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram171_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram173_run (by decide +kernel)

def box27686_11_gram171 : Tree 12 := .split 18 0x8793403132709840974084a787a387938493b193a07390738073a471a371437170319840 1 10 (147729214248674) box27686_11_gram172 box27686_11_gram173
private theorem box27686_11_gram171_checked : box27686_11_gram171.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram169_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram171_run box27686_11_gram171_left_eq box27686_11_gram171_right_eq box27686_11_gram172_checked box27686_11_gram173_checked

def box27686_11_gram169 : Tree 12 := .split 12 0x84a787938493809198719740917390738073974087a37031 1 7 (-124419100516101) box27686_11_gram170 box27686_11_gram171
private theorem box27686_11_gram169_checked : box27686_11_gram169.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram163_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram169_run box27686_11_gram169_left_eq box27686_11_gram169_right_eq box27686_11_gram170_checked box27686_11_gram171_checked

def box27686_11_gram163 : Tree 12 := .split 2 0xa341a471 3 7 (1871769474066) box27686_11_gram164 box27686_11_gram169
private theorem box27686_11_gram163_checked : box27686_11_gram163.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram157_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram163_run box27686_11_gram163_left_eq box27686_11_gram163_right_eq box27686_11_gram164_checked box27686_11_gram169_checked

def box27686_11_gram157 : Tree 12 := .split 4 0xa941974140314371 1 10 (136074157382387) box27686_11_gram158 box27686_11_gram163
private theorem box27686_11_gram157_checked : box27686_11_gram157.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram147_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram157_run box27686_11_gram157_left_eq box27686_11_gram157_right_eq box27686_11_gram158_checked box27686_11_gram163_checked

def box27686_11_gram147 : Tree 12 := .split 0 0x0 1 7 (-136074157382388) box27686_11_gram148 box27686_11_gram157
theorem box27686_11_gram147_checked : box27686_11_gram147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram129_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram147_run box27686_11_gram147_left_eq box27686_11_gram147_right_eq box27686_11_gram148_checked box27686_11_gram157_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
