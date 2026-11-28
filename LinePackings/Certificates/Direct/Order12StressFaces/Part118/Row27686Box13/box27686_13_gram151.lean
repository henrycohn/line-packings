module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

/-! # Gram checks for row 27686 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_13_gram151_run : box27686_13_gram127_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram127_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram127_right

private def box27686_13_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram127_right 0 0 1 7 (-136710626180801) false).map Grid.toRows)
private def box27686_13_gram151_left : Option (Grid 12) := box27686_13_gram151_leftRows.map Grid.ofRows
private theorem box27686_13_gram151_left_eq : splitChild? row27686Orientation.signs box27686_13_gram127_right 0 0 1 7 (-136710626180801) false = box27686_13_gram151_left := by decide +kernel

private def box27686_13_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram127_right 0 0 1 7 (-136710626180801) true).map Grid.toRows)
private def box27686_13_gram151_right : Option (Grid 12) := box27686_13_gram151_rightRows.map Grid.ofRows
private theorem box27686_13_gram151_right_eq : splitChild? row27686Orientation.signs box27686_13_gram127_right 0 0 1 7 (-136710626180801) true = box27686_13_gram151_right := by decide +kernel

private def box27686_13_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram151_left.bind (run row27686Orientation.signs 9 0x43709740a9749574507375a1974175317031))).map Grid.toRows)
private def box27686_13_gram152_run0 : Option (Grid 12) := box27686_13_gram152_run0Rows.map Grid.ofRows
private theorem box27686_13_gram152_run0_eq : (box27686_13_gram151_left.bind (run row27686Orientation.signs 9 0x43709740a9749574507375a1974175317031)) = box27686_13_gram152_run0 := by decide +kernel

private theorem box27686_13_gram152_run : box27686_13_gram151_left.bind (run row27686Orientation.signs 9 0x43709740a9749574507375a1974175317031) = box27686_13_gram152_run0 :=
  box27686_13_gram152_run0_eq

private def box27686_13_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram152_run0 0 0 1 10 (136710626180799) false).map Grid.toRows)
private def box27686_13_gram152_left : Option (Grid 12) := box27686_13_gram152_leftRows.map Grid.ofRows
private theorem box27686_13_gram152_left_eq : splitChild? row27686Orientation.signs box27686_13_gram152_run0 0 0 1 10 (136710626180799) false = box27686_13_gram152_left := by decide +kernel

private def box27686_13_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram152_run0 0 0 1 10 (136710626180799) true).map Grid.toRows)
private def box27686_13_gram152_right : Option (Grid 12) := box27686_13_gram152_rightRows.map Grid.ofRows
private theorem box27686_13_gram152_right_eq : splitChild? row27686Orientation.signs box27686_13_gram152_run0 0 0 1 10 (136710626180799) true = box27686_13_gram152_right := by decide +kernel

private def box27686_13_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram152_left.bind (run row27686Orientation.signs 3 0xa471a051a341))).map Grid.toRows)
private def box27686_13_gram153_run0 : Option (Grid 12) := box27686_13_gram153_run0Rows.map Grid.ofRows
private theorem box27686_13_gram153_run0_eq : (box27686_13_gram152_left.bind (run row27686Orientation.signs 3 0xa471a051a341)) = box27686_13_gram153_run0 := by decide +kernel

private theorem box27686_13_gram153_run : box27686_13_gram152_left.bind (run row27686Orientation.signs 3 0xa471a051a341) = box27686_13_gram153_run0 :=
  box27686_13_gram153_run0_eq

private def box27686_13_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram153_run0 0 0 3 7 (2716152159483) false).map Grid.toRows)
private def box27686_13_gram153_left : Option (Grid 12) := box27686_13_gram153_leftRows.map Grid.ofRows
private theorem box27686_13_gram153_left_eq : splitChild? row27686Orientation.signs box27686_13_gram153_run0 0 0 3 7 (2716152159483) false = box27686_13_gram153_left := by decide +kernel

private def box27686_13_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram153_run0 0 0 3 7 (2716152159483) true).map Grid.toRows)
private def box27686_13_gram153_right : Option (Grid 12) := box27686_13_gram153_rightRows.map Grid.ofRows
private theorem box27686_13_gram153_right_eq : splitChild? row27686Orientation.signs box27686_13_gram153_run0 0 0 3 7 (2716152159483) true = box27686_13_gram153_right := by decide +kernel

private def box27686_13_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram153_left.bind (run row27686Orientation.signs 32 0x73a88793a341a490987087a38793a9838091a341a4909870a9408793a9839173907380739870974087a3907380738091a341a0414031974087a39173a37143717031))).map Grid.toRows)
private def box27686_13_gram154_run0 : Option (Grid 12) := box27686_13_gram154_run0Rows.map Grid.ofRows
private theorem box27686_13_gram154_run0_eq : (box27686_13_gram153_left.bind (run row27686Orientation.signs 32 0x73a88793a341a490987087a38793a9838091a341a4909870a9408793a9839173907380739870974087a3907380738091a341a0414031974087a39173a37143717031)) = box27686_13_gram154_run0 := by decide +kernel

private def box27686_13_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram154_run0.bind (run row27686Orientation.signs 1 0x73a8))).map Grid.toRows)
private def box27686_13_gram154_run32 : Option (Grid 12) := box27686_13_gram154_run32Rows.map Grid.ofRows
private theorem box27686_13_gram154_run32_eq : (box27686_13_gram154_run0.bind (run row27686Orientation.signs 1 0x73a8)) = box27686_13_gram154_run32 := by decide +kernel

private theorem box27686_13_gram154_run : box27686_13_gram153_left.bind (run row27686Orientation.signs 33 0x73a88793a341a490987087a38793a9838091a341a4909870a9408793a9839173907380739870974087a3907380738091a341a0414031974087a39173a37143717031) = box27686_13_gram154_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x73a88793a341a490987087a38793a9838091a341a4909870a9408793a9839173907380739870974087a3907380738091a341a0414031974087a39173a37143717031 box27686_13_gram154_run0_eq (box27686_13_gram154_run32_eq)

def box27686_13_gram154 : Tree 12 := .close 33 0x73a88793a341a490987087a38793a9838091a341a4909870a9408793a9839173907380739870974087a3907380738091a341a0414031974087a39173a37143717031
private theorem box27686_13_gram154_checked : box27686_13_gram154.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram153_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram154_run (by decide +kernel)

private def box27686_13_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram153_right.bind (run row27686Orientation.signs 23 0x73a88793a341a4909870a94080a78793a983907380739870974087a3a07390738073a3414031a37087a343717031))).map Grid.toRows)
private def box27686_13_gram155_run0 : Option (Grid 12) := box27686_13_gram155_run0Rows.map Grid.ofRows
private theorem box27686_13_gram155_run0_eq : (box27686_13_gram153_right.bind (run row27686Orientation.signs 23 0x73a88793a341a4909870a94080a78793a983907380739870974087a3a07390738073a3414031a37087a343717031)) = box27686_13_gram155_run0 := by decide +kernel

private theorem box27686_13_gram155_run : box27686_13_gram153_right.bind (run row27686Orientation.signs 23 0x73a88793a341a4909870a94080a78793a983907380739870974087a3a07390738073a3414031a37087a343717031) = box27686_13_gram155_run0 :=
  box27686_13_gram155_run0_eq

def box27686_13_gram155 : Tree 12 := .close 23 0x73a88793a341a4909870a94080a78793a983907380739870974087a3a07390738073a3414031a37087a343717031
private theorem box27686_13_gram155_checked : box27686_13_gram155.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram153_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram155_run (by decide +kernel)

def box27686_13_gram153 : Tree 12 := .split 3 0xa471a051a341 3 7 (2716152159483) box27686_13_gram154 box27686_13_gram155
private theorem box27686_13_gram153_checked : box27686_13_gram153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram152_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram153_run box27686_13_gram153_left_eq box27686_13_gram153_right_eq box27686_13_gram154_checked box27686_13_gram155_checked

private def box27686_13_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram152_right.bind (run row27686Orientation.signs 6 0xa34187a375a1a471a351a051))).map Grid.toRows)
private def box27686_13_gram156_run0 : Option (Grid 12) := box27686_13_gram156_run0Rows.map Grid.ofRows
private theorem box27686_13_gram156_run0_eq : (box27686_13_gram152_right.bind (run row27686Orientation.signs 6 0xa34187a375a1a471a351a051)) = box27686_13_gram156_run0 := by decide +kernel

private theorem box27686_13_gram156_run : box27686_13_gram152_right.bind (run row27686Orientation.signs 6 0xa34187a375a1a471a351a051) = box27686_13_gram156_run0 :=
  box27686_13_gram156_run0_eq

private def box27686_13_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram156_run0 0 0 3 7 (2716152159483) false).map Grid.toRows)
private def box27686_13_gram156_left : Option (Grid 12) := box27686_13_gram156_leftRows.map Grid.ofRows
private theorem box27686_13_gram156_left_eq : splitChild? row27686Orientation.signs box27686_13_gram156_run0 0 0 3 7 (2716152159483) false = box27686_13_gram156_left := by decide +kernel

private def box27686_13_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram156_run0 0 0 3 7 (2716152159483) true).map Grid.toRows)
private def box27686_13_gram156_right : Option (Grid 12) := box27686_13_gram156_rightRows.map Grid.ofRows
private theorem box27686_13_gram156_right_eq : splitChild? row27686Orientation.signs box27686_13_gram156_run0 0 0 3 7 (2716152159483) true = box27686_13_gram156_right := by decide +kernel

private def box27686_13_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram156_left.bind (run row27686Orientation.signs 13 0x879384939173907398709740907380734031974087a343717031))).map Grid.toRows)
private def box27686_13_gram157_run0 : Option (Grid 12) := box27686_13_gram157_run0Rows.map Grid.ofRows
private theorem box27686_13_gram157_run0_eq : (box27686_13_gram156_left.bind (run row27686Orientation.signs 13 0x879384939173907398709740907380734031974087a343717031)) = box27686_13_gram157_run0 := by decide +kernel

private theorem box27686_13_gram157_run : box27686_13_gram156_left.bind (run row27686Orientation.signs 13 0x879384939173907398709740907380734031974087a343717031) = box27686_13_gram157_run0 :=
  box27686_13_gram157_run0_eq

private def box27686_13_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram157_run0 0 0 1 10 (148321177565173) false).map Grid.toRows)
private def box27686_13_gram157_left : Option (Grid 12) := box27686_13_gram157_leftRows.map Grid.ofRows
private theorem box27686_13_gram157_left_eq : splitChild? row27686Orientation.signs box27686_13_gram157_run0 0 0 1 10 (148321177565173) false = box27686_13_gram157_left := by decide +kernel

private def box27686_13_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram157_run0 0 0 1 10 (148321177565173) true).map Grid.toRows)
private def box27686_13_gram157_right : Option (Grid 12) := box27686_13_gram157_rightRows.map Grid.ofRows
private theorem box27686_13_gram157_right_eq : splitChild? row27686Orientation.signs box27686_13_gram157_run0 0 0 1 10 (148321177565173) true = box27686_13_gram157_right := by decide +kernel

private def box27686_13_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram157_left.bind (run row27686Orientation.signs 32 0xa9b8ba85b573985385b995b8b7a8ba85857385b995b8b598b39885a487a3b7839873b573857384a095b8b7a8b398a38787a3b7839873b57385738073b7a8b398a38787a3a38787a3b7839873a38787a385a7a38787a38493a94080a7a38787a387939873a341a041987080a787a3957375a154a1a471a051a341))).map Grid.toRows)
private def box27686_13_gram158_run0 : Option (Grid 12) := box27686_13_gram158_run0Rows.map Grid.ofRows
private theorem box27686_13_gram158_run0_eq : (box27686_13_gram157_left.bind (run row27686Orientation.signs 32 0xa9b8ba85b573985385b995b8b7a8ba85857385b995b8b598b39885a487a3b7839873b573857384a095b8b7a8b398a38787a3b7839873b57385738073b7a8b398a38787a3a38787a3b7839873a38787a385a7a38787a38493a94080a7a38787a387939873a341a041987080a787a3957375a154a1a471a051a341)) = box27686_13_gram158_run0 := by decide +kernel

private def box27686_13_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram158_run0.bind (run row27686Orientation.signs 29 0xa9b8ba85b573985385b995b8b7a8ba85857385b995b8b598b39885a487a3b7839873b573857384a095b8b7a8b398a38787a3b7839873b5738573))).map Grid.toRows)
private def box27686_13_gram158_run32 : Option (Grid 12) := box27686_13_gram158_run32Rows.map Grid.ofRows
private theorem box27686_13_gram158_run32_eq : (box27686_13_gram158_run0.bind (run row27686Orientation.signs 29 0xa9b8ba85b573985385b995b8b7a8ba85857385b995b8b598b39885a487a3b7839873b573857384a095b8b7a8b398a38787a3b7839873b5738573)) = box27686_13_gram158_run32 := by decide +kernel

private theorem box27686_13_gram158_run : box27686_13_gram157_left.bind (run row27686Orientation.signs 61 0xa9b8ba85b573985385b995b8b7a8ba85857385b995b8b598b39885a487a3b7839873b573857384a095b8b7a8b398a38787a3b7839873b57385738073b7a8b398a38787a3a38787a3b7839873a38787a385a7a38787a38493a94080a7a38787a387939873a341a041987080a787a3957375a154a1a471a051a341) = box27686_13_gram158_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0xa9b8ba85b573985385b995b8b7a8ba85857385b995b8b598b39885a487a3b7839873b573857384a095b8b7a8b398a38787a3b7839873b57385738073b7a8b398a38787a3a38787a3b7839873a38787a385a7a38787a38493a94080a7a38787a387939873a341a041987080a787a3957375a154a1a471a051a341 box27686_13_gram158_run0_eq (box27686_13_gram158_run32_eq)

def box27686_13_gram158 : Tree 12 := .close 61 0xa9b8ba85b573985385b995b8b7a8ba85857385b995b8b598b39885a487a3b7839873b573857384a095b8b7a8b398a38787a3b7839873b57385738073b7a8b398a38787a3a38787a3b7839873a38787a385a7a38787a38493a94080a7a38787a387939873a341a041987080a787a3957375a154a1a471a051a341
private theorem box27686_13_gram158_checked : box27686_13_gram158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram157_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram158_run (by decide +kernel)

private def box27686_13_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram157_right.bind (run row27686Orientation.signs 32 0x40a9a9b89873ba81a940b19891a587a3b19381939873a351974095b8b39885a791a587a387939873957385735371a341a0414031a940984084a7437587a375a154a1a471a451a351a051a041))).map Grid.toRows)
private def box27686_13_gram159_run0 : Option (Grid 12) := box27686_13_gram159_run0Rows.map Grid.ofRows
private theorem box27686_13_gram159_run0_eq : (box27686_13_gram157_right.bind (run row27686Orientation.signs 32 0x40a9a9b89873ba81a940b19891a587a3b19381939873a351974095b8b39885a791a587a387939873957385735371a341a0414031a940984084a7437587a375a154a1a471a451a351a051a041)) = box27686_13_gram159_run0 := by decide +kernel

private def box27686_13_gram159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram159_run0.bind (run row27686Orientation.signs 6 0x40a9a9b89873ba81a940b198))).map Grid.toRows)
private def box27686_13_gram159_run32 : Option (Grid 12) := box27686_13_gram159_run32Rows.map Grid.ofRows
private theorem box27686_13_gram159_run32_eq : (box27686_13_gram159_run0.bind (run row27686Orientation.signs 6 0x40a9a9b89873ba81a940b198)) = box27686_13_gram159_run32 := by decide +kernel

private theorem box27686_13_gram159_run : box27686_13_gram157_right.bind (run row27686Orientation.signs 38 0x40a9a9b89873ba81a940b19891a587a3b19381939873a351974095b8b39885a791a587a387939873957385735371a341a0414031a940984084a7437587a375a154a1a471a451a351a051a041) = box27686_13_gram159_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x40a9a9b89873ba81a940b19891a587a3b19381939873a351974095b8b39885a791a587a387939873957385735371a341a0414031a940984084a7437587a375a154a1a471a451a351a051a041 box27686_13_gram159_run0_eq (box27686_13_gram159_run32_eq)

def box27686_13_gram159 : Tree 12 := .close 38 0x40a9a9b89873ba81a940b19891a587a3b19381939873a351974095b8b39885a791a587a387939873957385735371a341a0414031a940984084a7437587a375a154a1a471a451a351a051a041
private theorem box27686_13_gram159_checked : box27686_13_gram159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram157_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram159_run (by decide +kernel)

def box27686_13_gram157 : Tree 12 := .split 13 0x879384939173907398709740907380734031974087a343717031 1 10 (148321177565173) box27686_13_gram158 box27686_13_gram159
private theorem box27686_13_gram157_checked : box27686_13_gram157.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram156_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram157_run box27686_13_gram157_left_eq box27686_13_gram157_right_eq box27686_13_gram158_checked box27686_13_gram159_checked

private def box27686_13_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram156_right.bind (run row27686Orientation.signs 26 0x73a8a37575a387939873a34198a0a4908793a983a07390738073a35140319870a9409740a37587a3907380735371437175317031))).map Grid.toRows)
private def box27686_13_gram160_run0 : Option (Grid 12) := box27686_13_gram160_run0Rows.map Grid.ofRows
private theorem box27686_13_gram160_run0_eq : (box27686_13_gram156_right.bind (run row27686Orientation.signs 26 0x73a8a37575a387939873a34198a0a4908793a983a07390738073a35140319870a9409740a37587a3907380735371437175317031)) = box27686_13_gram160_run0 := by decide +kernel

private theorem box27686_13_gram160_run : box27686_13_gram156_right.bind (run row27686Orientation.signs 26 0x73a8a37575a387939873a34198a0a4908793a983a07390738073a35140319870a9409740a37587a3907380735371437175317031) = box27686_13_gram160_run0 :=
  box27686_13_gram160_run0_eq

def box27686_13_gram160 : Tree 12 := .close 26 0x73a8a37575a387939873a34198a0a4908793a983a07390738073a35140319870a9409740a37587a3907380735371437175317031
private theorem box27686_13_gram160_checked : box27686_13_gram160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram156_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram160_run (by decide +kernel)

def box27686_13_gram156 : Tree 12 := .split 6 0xa34187a375a1a471a351a051 3 7 (2716152159483) box27686_13_gram157 box27686_13_gram160
private theorem box27686_13_gram156_checked : box27686_13_gram156.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram152_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram156_run box27686_13_gram156_left_eq box27686_13_gram156_right_eq box27686_13_gram157_checked box27686_13_gram160_checked

def box27686_13_gram152 : Tree 12 := .split 9 0x43709740a9749574507375a1974175317031 1 10 (136710626180799) box27686_13_gram153 box27686_13_gram156
private theorem box27686_13_gram152_checked : box27686_13_gram152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram151_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram152_run box27686_13_gram152_left_eq box27686_13_gram152_right_eq box27686_13_gram153_checked box27686_13_gram156_checked

private def box27686_13_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram151_right.bind (run row27686Orientation.signs 3 0xa94197417031))).map Grid.toRows)
private def box27686_13_gram161_run0 : Option (Grid 12) := box27686_13_gram161_run0Rows.map Grid.ofRows
private theorem box27686_13_gram161_run0_eq : (box27686_13_gram151_right.bind (run row27686Orientation.signs 3 0xa94197417031)) = box27686_13_gram161_run0 := by decide +kernel

private theorem box27686_13_gram161_run : box27686_13_gram151_right.bind (run row27686Orientation.signs 3 0xa94197417031) = box27686_13_gram161_run0 :=
  box27686_13_gram161_run0_eq

private def box27686_13_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram161_run0 0 0 1 10 (136710626180799) false).map Grid.toRows)
private def box27686_13_gram161_left : Option (Grid 12) := box27686_13_gram161_leftRows.map Grid.ofRows
private theorem box27686_13_gram161_left_eq : splitChild? row27686Orientation.signs box27686_13_gram161_run0 0 0 1 10 (136710626180799) false = box27686_13_gram161_left := by decide +kernel

private def box27686_13_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram161_run0 0 0 1 10 (136710626180799) true).map Grid.toRows)
private def box27686_13_gram161_right : Option (Grid 12) := box27686_13_gram161_rightRows.map Grid.ofRows
private theorem box27686_13_gram161_right_eq : splitChild? row27686Orientation.signs box27686_13_gram161_run0 0 0 1 10 (136710626180799) true = box27686_13_gram161_right := by decide +kernel

private theorem box27686_13_gram162_run : box27686_13_gram161_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram161_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram161_left

private def box27686_13_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram161_left 0 0 3 7 (2716152159483) false).map Grid.toRows)
private def box27686_13_gram162_left : Option (Grid 12) := box27686_13_gram162_leftRows.map Grid.ofRows
private theorem box27686_13_gram162_left_eq : splitChild? row27686Orientation.signs box27686_13_gram161_left 0 0 3 7 (2716152159483) false = box27686_13_gram162_left := by decide +kernel

private def box27686_13_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram161_left 0 0 3 7 (2716152159483) true).map Grid.toRows)
private def box27686_13_gram162_right : Option (Grid 12) := box27686_13_gram162_rightRows.map Grid.ofRows
private theorem box27686_13_gram162_right_eq : splitChild? row27686Orientation.signs box27686_13_gram161_left 0 0 3 7 (2716152159483) true = box27686_13_gram162_right := by decide +kernel

private theorem box27686_13_gram163_run : box27686_13_gram162_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram162_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram162_left

private def box27686_13_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram162_left 0 0 1 7 (-125100074796427) false).map Grid.toRows)
private def box27686_13_gram163_left : Option (Grid 12) := box27686_13_gram163_leftRows.map Grid.ofRows
private theorem box27686_13_gram163_left_eq : splitChild? row27686Orientation.signs box27686_13_gram162_left 0 0 1 7 (-125100074796427) false = box27686_13_gram163_left := by decide +kernel

private def box27686_13_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram162_left 0 0 1 7 (-125100074796427) true).map Grid.toRows)
private def box27686_13_gram163_right : Option (Grid 12) := box27686_13_gram163_rightRows.map Grid.ofRows
private theorem box27686_13_gram163_right_eq : splitChild? row27686Orientation.signs box27686_13_gram162_left 0 0 1 7 (-125100074796427) true = box27686_13_gram163_right := by decide +kernel

private def box27686_13_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram163_left.bind (run row27686Orientation.signs 10 0xa094a98398739871974087a3a073a471a3717031))).map Grid.toRows)
private def box27686_13_gram164_run0 : Option (Grid 12) := box27686_13_gram164_run0Rows.map Grid.ofRows
private theorem box27686_13_gram164_run0_eq : (box27686_13_gram163_left.bind (run row27686Orientation.signs 10 0xa094a98398739871974087a3a073a471a3717031)) = box27686_13_gram164_run0 := by decide +kernel

private theorem box27686_13_gram164_run : box27686_13_gram163_left.bind (run row27686Orientation.signs 10 0xa094a98398739871974087a3a073a471a3717031) = box27686_13_gram164_run0 :=
  box27686_13_gram164_run0_eq

def box27686_13_gram164 : Tree 12 := .close 10 0xa094a98398739871974087a3a073a471a3717031
private theorem box27686_13_gram164_checked : box27686_13_gram164.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram163_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram164_run (by decide +kernel)

private def box27686_13_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram163_right.bind (run row27686Orientation.signs 17 0xa094a0848493a983a0839073807380919871a041974087a39143a471a37143717031))).map Grid.toRows)
private def box27686_13_gram165_run0 : Option (Grid 12) := box27686_13_gram165_run0Rows.map Grid.ofRows
private theorem box27686_13_gram165_run0_eq : (box27686_13_gram163_right.bind (run row27686Orientation.signs 17 0xa094a0848493a983a0839073807380919871a041974087a39143a471a37143717031)) = box27686_13_gram165_run0 := by decide +kernel

private theorem box27686_13_gram165_run : box27686_13_gram163_right.bind (run row27686Orientation.signs 17 0xa094a0848493a983a0839073807380919871a041974087a39143a471a37143717031) = box27686_13_gram165_run0 :=
  box27686_13_gram165_run0_eq

def box27686_13_gram165 : Tree 12 := .close 17 0xa094a0848493a983a0839073807380919871a041974087a39143a471a37143717031
private theorem box27686_13_gram165_checked : box27686_13_gram165.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram163_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram165_run (by decide +kernel)

def box27686_13_gram163 : Tree 12 := .split 0 0x0 1 7 (-125100074796427) box27686_13_gram164 box27686_13_gram165
private theorem box27686_13_gram163_checked : box27686_13_gram163.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram162_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram163_run box27686_13_gram163_left_eq box27686_13_gram163_right_eq box27686_13_gram164_checked box27686_13_gram165_checked

private theorem box27686_13_gram166_run : box27686_13_gram162_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram162_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram162_right

private def box27686_13_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram162_right 0 0 1 7 (-125100074796427) false).map Grid.toRows)
private def box27686_13_gram166_left : Option (Grid 12) := box27686_13_gram166_leftRows.map Grid.ofRows
private theorem box27686_13_gram166_left_eq : splitChild? row27686Orientation.signs box27686_13_gram162_right 0 0 1 7 (-125100074796427) false = box27686_13_gram166_left := by decide +kernel

private def box27686_13_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram162_right 0 0 1 7 (-125100074796427) true).map Grid.toRows)
private def box27686_13_gram166_right : Option (Grid 12) := box27686_13_gram166_rightRows.map Grid.ofRows
private theorem box27686_13_gram166_right_eq : splitChild? row27686Orientation.signs box27686_13_gram162_right 0 0 1 7 (-125100074796427) true = box27686_13_gram166_right := by decide +kernel

private def box27686_13_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram166_left.bind (run row27686Orientation.signs 13 0xa094a983a07390739871a3414031974087a3a471a37143717031))).map Grid.toRows)
private def box27686_13_gram167_run0 : Option (Grid 12) := box27686_13_gram167_run0Rows.map Grid.ofRows
private theorem box27686_13_gram167_run0_eq : (box27686_13_gram166_left.bind (run row27686Orientation.signs 13 0xa094a983a07390739871a3414031974087a3a471a37143717031)) = box27686_13_gram167_run0 := by decide +kernel

private theorem box27686_13_gram167_run : box27686_13_gram166_left.bind (run row27686Orientation.signs 13 0xa094a983a07390739871a3414031974087a3a471a37143717031) = box27686_13_gram167_run0 :=
  box27686_13_gram167_run0_eq

def box27686_13_gram167 : Tree 12 := .close 13 0xa094a983a07390739871a3414031974087a3a471a37143717031
private theorem box27686_13_gram167_checked : box27686_13_gram167.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram166_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram167_run (by decide +kernel)

private def box27686_13_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram166_right.bind (run row27686Orientation.signs 15 0xa094a0848493a983a073907380739871974087a39143a471a37143717031))).map Grid.toRows)
private def box27686_13_gram168_run0 : Option (Grid 12) := box27686_13_gram168_run0Rows.map Grid.ofRows
private theorem box27686_13_gram168_run0_eq : (box27686_13_gram166_right.bind (run row27686Orientation.signs 15 0xa094a0848493a983a073907380739871974087a39143a471a37143717031)) = box27686_13_gram168_run0 := by decide +kernel

private theorem box27686_13_gram168_run : box27686_13_gram166_right.bind (run row27686Orientation.signs 15 0xa094a0848493a983a073907380739871974087a39143a471a37143717031) = box27686_13_gram168_run0 :=
  box27686_13_gram168_run0_eq

def box27686_13_gram168 : Tree 12 := .close 15 0xa094a0848493a983a073907380739871974087a39143a471a37143717031
private theorem box27686_13_gram168_checked : box27686_13_gram168.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram166_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram168_run (by decide +kernel)

def box27686_13_gram166 : Tree 12 := .split 0 0x0 1 7 (-125100074796427) box27686_13_gram167 box27686_13_gram168
private theorem box27686_13_gram166_checked : box27686_13_gram166.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram162_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram166_run box27686_13_gram166_left_eq box27686_13_gram166_right_eq box27686_13_gram167_checked box27686_13_gram168_checked

def box27686_13_gram162 : Tree 12 := .split 0 0x0 3 7 (2716152159483) box27686_13_gram163 box27686_13_gram166
private theorem box27686_13_gram162_checked : box27686_13_gram162.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram161_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram162_run box27686_13_gram162_left_eq box27686_13_gram162_right_eq box27686_13_gram163_checked box27686_13_gram166_checked

private def box27686_13_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram161_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471))).map Grid.toRows)
private def box27686_13_gram169_run0 : Option (Grid 12) := box27686_13_gram169_run0Rows.map Grid.ofRows
private theorem box27686_13_gram169_run0_eq : (box27686_13_gram161_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471)) = box27686_13_gram169_run0 := by decide +kernel

private theorem box27686_13_gram169_run : box27686_13_gram161_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471) = box27686_13_gram169_run0 :=
  box27686_13_gram169_run0_eq

private def box27686_13_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram169_run0 0 0 3 7 (2716152159483) false).map Grid.toRows)
private def box27686_13_gram169_left : Option (Grid 12) := box27686_13_gram169_leftRows.map Grid.ofRows
private theorem box27686_13_gram169_left_eq : splitChild? row27686Orientation.signs box27686_13_gram169_run0 0 0 3 7 (2716152159483) false = box27686_13_gram169_left := by decide +kernel

private def box27686_13_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram169_run0 0 0 3 7 (2716152159483) true).map Grid.toRows)
private def box27686_13_gram169_right : Option (Grid 12) := box27686_13_gram169_rightRows.map Grid.ofRows
private theorem box27686_13_gram169_right_eq : splitChild? row27686Orientation.signs box27686_13_gram169_run0 0 0 3 7 (2716152159483) true = box27686_13_gram169_right := by decide +kernel

private def box27686_13_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram169_left.bind (run row27686Orientation.signs 22 0x87938493984084a78793984084a7879384938073809197409173907398714031974087a39173914343717031))).map Grid.toRows)
private def box27686_13_gram170_run0 : Option (Grid 12) := box27686_13_gram170_run0Rows.map Grid.ofRows
private theorem box27686_13_gram170_run0_eq : (box27686_13_gram169_left.bind (run row27686Orientation.signs 22 0x87938493984084a78793984084a7879384938073809197409173907398714031974087a39173914343717031)) = box27686_13_gram170_run0 := by decide +kernel

private theorem box27686_13_gram170_run : box27686_13_gram169_left.bind (run row27686Orientation.signs 22 0x87938493984084a78793984084a7879384938073809197409173907398714031974087a39173914343717031) = box27686_13_gram170_run0 :=
  box27686_13_gram170_run0_eq

private def box27686_13_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram170_run0 0 0 1 7 (-125100074796427) false).map Grid.toRows)
private def box27686_13_gram170_left : Option (Grid 12) := box27686_13_gram170_leftRows.map Grid.ofRows
private theorem box27686_13_gram170_left_eq : splitChild? row27686Orientation.signs box27686_13_gram170_run0 0 0 1 7 (-125100074796427) false = box27686_13_gram170_left := by decide +kernel

private def box27686_13_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram170_run0 0 0 1 7 (-125100074796427) true).map Grid.toRows)
private def box27686_13_gram170_right : Option (Grid 12) := box27686_13_gram170_rightRows.map Grid.ofRows
private theorem box27686_13_gram170_right_eq : splitChild? row27686Orientation.signs box27686_13_gram170_run0 0 0 1 7 (-125100074796427) true = box27686_13_gram170_right := by decide +kernel

private def box27686_13_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram170_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b198b19391738173b3988793987352733270a9409840974084a787a387938493a07390738073a471a37170319840))).map Grid.toRows)
private def box27686_13_gram171_run0 : Option (Grid 12) := box27686_13_gram171_run0Rows.map Grid.ofRows
private theorem box27686_13_gram171_run0_eq : (box27686_13_gram170_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b198b19391738173b3988793987352733270a9409840974084a787a387938493a07390738073a471a37170319840)) = box27686_13_gram171_run0 := by decide +kernel

private theorem box27686_13_gram171_run : box27686_13_gram170_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b198b19391738173b3988793987352733270a9409840974084a787a387938493a07390738073a471a37170319840) = box27686_13_gram171_run0 :=
  box27686_13_gram171_run0_eq

def box27686_13_gram171 : Tree 12 := .close 32 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b198b19391738173b3988793987352733270a9409840974084a787a387938493a07390738073a471a37170319840
private theorem box27686_13_gram171_checked : box27686_13_gram171.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram170_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram171_run (by decide +kernel)

private def box27686_13_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram170_right.bind (run row27686Orientation.signs 21 0xb193b78381739073b7a8b39887939873917397408793a04140313270984087a3a4718471a37143717031))).map Grid.toRows)
private def box27686_13_gram172_run0 : Option (Grid 12) := box27686_13_gram172_run0Rows.map Grid.ofRows
private theorem box27686_13_gram172_run0_eq : (box27686_13_gram170_right.bind (run row27686Orientation.signs 21 0xb193b78381739073b7a8b39887939873917397408793a04140313270984087a3a4718471a37143717031)) = box27686_13_gram172_run0 := by decide +kernel

private theorem box27686_13_gram172_run : box27686_13_gram170_right.bind (run row27686Orientation.signs 21 0xb193b78381739073b7a8b39887939873917397408793a04140313270984087a3a4718471a37143717031) = box27686_13_gram172_run0 :=
  box27686_13_gram172_run0_eq

private def box27686_13_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram172_run0 0 0 1 10 (148321177565173) false).map Grid.toRows)
private def box27686_13_gram172_left : Option (Grid 12) := box27686_13_gram172_leftRows.map Grid.ofRows
private theorem box27686_13_gram172_left_eq : splitChild? row27686Orientation.signs box27686_13_gram172_run0 0 0 1 10 (148321177565173) false = box27686_13_gram172_left := by decide +kernel

private def box27686_13_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram172_run0 0 0 1 10 (148321177565173) true).map Grid.toRows)
private def box27686_13_gram172_right : Option (Grid 12) := box27686_13_gram172_rightRows.map Grid.ofRows
private theorem box27686_13_gram172_right_eq : splitChild? row27686Orientation.signs box27686_13_gram172_run0 0 0 1 10 (148321177565173) true = box27686_13_gram172_right := by decide +kernel

private def box27686_13_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram172_left.bind (run row27686Orientation.signs 12 0xa983a341a490a370a94073a8a094a983a471a371a051a341))).map Grid.toRows)
private def box27686_13_gram173_run0 : Option (Grid 12) := box27686_13_gram173_run0Rows.map Grid.ofRows
private theorem box27686_13_gram173_run0_eq : (box27686_13_gram172_left.bind (run row27686Orientation.signs 12 0xa983a341a490a370a94073a8a094a983a471a371a051a341)) = box27686_13_gram173_run0 := by decide +kernel

private theorem box27686_13_gram173_run : box27686_13_gram172_left.bind (run row27686Orientation.signs 12 0xa983a341a490a370a94073a8a094a983a471a371a051a341) = box27686_13_gram173_run0 :=
  box27686_13_gram173_run0_eq

def box27686_13_gram173 : Tree 12 := .close 12 0xa983a341a490a370a94073a8a094a983a471a371a051a341
private theorem box27686_13_gram173_checked : box27686_13_gram173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram172_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram173_run (by decide +kernel)

private def box27686_13_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram172_right.bind (run row27686Orientation.signs 29 0xb753b732b3a9a9b8b7a8b265b573ba81b781a940b7a8b398b19887a3b1939873527381735371a341a041b37587a3b57375a1ba81a471a371a051))).map Grid.toRows)
private def box27686_13_gram174_run0 : Option (Grid 12) := box27686_13_gram174_run0Rows.map Grid.ofRows
private theorem box27686_13_gram174_run0_eq : (box27686_13_gram172_right.bind (run row27686Orientation.signs 29 0xb753b732b3a9a9b8b7a8b265b573ba81b781a940b7a8b398b19887a3b1939873527381735371a341a041b37587a3b57375a1ba81a471a371a051)) = box27686_13_gram174_run0 := by decide +kernel

private theorem box27686_13_gram174_run : box27686_13_gram172_right.bind (run row27686Orientation.signs 29 0xb753b732b3a9a9b8b7a8b265b573ba81b781a940b7a8b398b19887a3b1939873527381735371a341a041b37587a3b57375a1ba81a471a371a051) = box27686_13_gram174_run0 :=
  box27686_13_gram174_run0_eq

def box27686_13_gram174 : Tree 12 := .close 29 0xb753b732b3a9a9b8b7a8b265b573ba81b781a940b7a8b398b19887a3b1939873527381735371a341a041b37587a3b57375a1ba81a471a371a051
private theorem box27686_13_gram174_checked : box27686_13_gram174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram172_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram174_run (by decide +kernel)

def box27686_13_gram172 : Tree 12 := .split 21 0xb193b78381739073b7a8b39887939873917397408793a04140313270984087a3a4718471a37143717031 1 10 (148321177565173) box27686_13_gram173 box27686_13_gram174
private theorem box27686_13_gram172_checked : box27686_13_gram172.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram170_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram172_run box27686_13_gram172_left_eq box27686_13_gram172_right_eq box27686_13_gram173_checked box27686_13_gram174_checked

def box27686_13_gram170 : Tree 12 := .split 22 0x87938493984084a78793984084a7879384938073809197409173907398714031974087a39173914343717031 1 7 (-125100074796427) box27686_13_gram171 box27686_13_gram172
private theorem box27686_13_gram170_checked : box27686_13_gram170.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram169_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram170_run box27686_13_gram170_left_eq box27686_13_gram170_right_eq box27686_13_gram171_checked box27686_13_gram172_checked

private def box27686_13_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram169_right.bind (run row27686Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box27686_13_gram175_run0 : Option (Grid 12) := box27686_13_gram175_run0Rows.map Grid.ofRows
private theorem box27686_13_gram175_run0_eq : (box27686_13_gram169_right.bind (run row27686Orientation.signs 1 0x87a3)) = box27686_13_gram175_run0 := by decide +kernel

private theorem box27686_13_gram175_run : box27686_13_gram169_right.bind (run row27686Orientation.signs 1 0x87a3) = box27686_13_gram175_run0 :=
  box27686_13_gram175_run0_eq

private def box27686_13_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram175_run0 0 0 1 7 (-125100074796427) false).map Grid.toRows)
private def box27686_13_gram175_left : Option (Grid 12) := box27686_13_gram175_leftRows.map Grid.ofRows
private theorem box27686_13_gram175_left_eq : splitChild? row27686Orientation.signs box27686_13_gram175_run0 0 0 1 7 (-125100074796427) false = box27686_13_gram175_left := by decide +kernel

private def box27686_13_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram175_run0 0 0 1 7 (-125100074796427) true).map Grid.toRows)
private def box27686_13_gram175_right : Option (Grid 12) := box27686_13_gram175_rightRows.map Grid.ofRows
private theorem box27686_13_gram175_right_eq : splitChild? row27686Orientation.signs box27686_13_gram175_run0 0 0 1 7 (-125100074796427) true = box27686_13_gram175_right := by decide +kernel

private def box27686_13_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram175_left.bind (run row27686Orientation.signs 32 0xb265527475b3b783b573b273b75342a0b3a9a9b8b7a8ba81b781b198b1938173a940b39887939873917397409810a27352739173a073907380738091a34140313270974087a3914375a1a4715471a37143717031))).map Grid.toRows)
private def box27686_13_gram176_run0 : Option (Grid 12) := box27686_13_gram176_run0Rows.map Grid.ofRows
private theorem box27686_13_gram176_run0_eq : (box27686_13_gram175_left.bind (run row27686Orientation.signs 32 0xb265527475b3b783b573b273b75342a0b3a9a9b8b7a8ba81b781b198b1938173a940b39887939873917397409810a27352739173a073907380738091a34140313270974087a3914375a1a4715471a37143717031)) = box27686_13_gram176_run0 := by decide +kernel

private def box27686_13_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram176_run0.bind (run row27686Orientation.signs 10 0xb265527475b3b783b573b273b75342a0b3a9a9b8))).map Grid.toRows)
private def box27686_13_gram176_run32 : Option (Grid 12) := box27686_13_gram176_run32Rows.map Grid.ofRows
private theorem box27686_13_gram176_run32_eq : (box27686_13_gram176_run0.bind (run row27686Orientation.signs 10 0xb265527475b3b783b573b273b75342a0b3a9a9b8)) = box27686_13_gram176_run32 := by decide +kernel

private theorem box27686_13_gram176_run : box27686_13_gram175_left.bind (run row27686Orientation.signs 42 0xb265527475b3b783b573b273b75342a0b3a9a9b8b7a8ba81b781b198b1938173a940b39887939873917397409810a27352739173a073907380738091a34140313270974087a3914375a1a4715471a37143717031) = box27686_13_gram176_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xb265527475b3b783b573b273b75342a0b3a9a9b8b7a8ba81b781b198b1938173a940b39887939873917397409810a27352739173a073907380738091a34140313270974087a3914375a1a4715471a37143717031 box27686_13_gram176_run0_eq (box27686_13_gram176_run32_eq)

def box27686_13_gram176 : Tree 12 := .close 42 0xb265527475b3b783b573b273b75342a0b3a9a9b8b7a8ba81b781b198b1938173a940b39887939873917397409810a27352739173a073907380738091a34140313270974087a3914375a1a4715471a37143717031
private theorem box27686_13_gram176_checked : box27686_13_gram176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram175_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram176_run (by decide +kernel)

private def box27686_13_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram175_right.bind (run row27686Orientation.signs 17 0x8793b783a9409840974084a787938493403132709740981080739143a47143717031))).map Grid.toRows)
private def box27686_13_gram177_run0 : Option (Grid 12) := box27686_13_gram177_run0Rows.map Grid.ofRows
private theorem box27686_13_gram177_run0_eq : (box27686_13_gram175_right.bind (run row27686Orientation.signs 17 0x8793b783a9409840974084a787938493403132709740981080739143a47143717031)) = box27686_13_gram177_run0 := by decide +kernel

private theorem box27686_13_gram177_run : box27686_13_gram175_right.bind (run row27686Orientation.signs 17 0x8793b783a9409840974084a787938493403132709740981080739143a47143717031) = box27686_13_gram177_run0 :=
  box27686_13_gram177_run0_eq

private def box27686_13_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram177_run0 0 0 1 10 (148321177565173) false).map Grid.toRows)
private def box27686_13_gram177_left : Option (Grid 12) := box27686_13_gram177_leftRows.map Grid.ofRows
private theorem box27686_13_gram177_left_eq : splitChild? row27686Orientation.signs box27686_13_gram177_run0 0 0 1 10 (148321177565173) false = box27686_13_gram177_left := by decide +kernel

private def box27686_13_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram177_run0 0 0 1 10 (148321177565173) true).map Grid.toRows)
private def box27686_13_gram177_right : Option (Grid 12) := box27686_13_gram177_rightRows.map Grid.ofRows
private theorem box27686_13_gram177_right_eq : splitChild? row27686Orientation.signs box27686_13_gram177_run0 0 0 1 10 (148321177565173) true = box27686_13_gram177_right := by decide +kernel

private def box27686_13_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram177_left.bind (run row27686Orientation.signs 9 0xa09790a4a094a983a073a471a371a051a341))).map Grid.toRows)
private def box27686_13_gram178_run0 : Option (Grid 12) := box27686_13_gram178_run0Rows.map Grid.ofRows
private theorem box27686_13_gram178_run0_eq : (box27686_13_gram177_left.bind (run row27686Orientation.signs 9 0xa09790a4a094a983a073a471a371a051a341)) = box27686_13_gram178_run0 := by decide +kernel

private theorem box27686_13_gram178_run : box27686_13_gram177_left.bind (run row27686Orientation.signs 9 0xa09790a4a094a983a073a471a371a051a341) = box27686_13_gram178_run0 :=
  box27686_13_gram178_run0_eq

def box27686_13_gram178 : Tree 12 := .close 9 0xa09790a4a094a983a073a471a371a051a341
private theorem box27686_13_gram178_checked : box27686_13_gram178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram177_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram178_run (by decide +kernel)

private def box27686_13_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram177_right.bind (run row27686Orientation.signs 20 0x52b6b2a3b573b3a9b7a8b39887a3a9839873a27352735371a341a94087a375a1a471a051a341a041))).map Grid.toRows)
private def box27686_13_gram179_run0 : Option (Grid 12) := box27686_13_gram179_run0Rows.map Grid.ofRows
private theorem box27686_13_gram179_run0_eq : (box27686_13_gram177_right.bind (run row27686Orientation.signs 20 0x52b6b2a3b573b3a9b7a8b39887a3a9839873a27352735371a341a94087a375a1a471a051a341a041)) = box27686_13_gram179_run0 := by decide +kernel

private theorem box27686_13_gram179_run : box27686_13_gram177_right.bind (run row27686Orientation.signs 20 0x52b6b2a3b573b3a9b7a8b39887a3a9839873a27352735371a341a94087a375a1a471a051a341a041) = box27686_13_gram179_run0 :=
  box27686_13_gram179_run0_eq

def box27686_13_gram179 : Tree 12 := .close 20 0x52b6b2a3b573b3a9b7a8b39887a3a9839873a27352735371a341a94087a375a1a471a051a341a041
private theorem box27686_13_gram179_checked : box27686_13_gram179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram177_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram179_run (by decide +kernel)

def box27686_13_gram177 : Tree 12 := .split 17 0x8793b783a9409840974084a787938493403132709740981080739143a47143717031 1 10 (148321177565173) box27686_13_gram178 box27686_13_gram179
private theorem box27686_13_gram177_checked : box27686_13_gram177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram175_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram177_run box27686_13_gram177_left_eq box27686_13_gram177_right_eq box27686_13_gram178_checked box27686_13_gram179_checked

def box27686_13_gram175 : Tree 12 := .split 1 0x87a3 1 7 (-125100074796427) box27686_13_gram176 box27686_13_gram177
private theorem box27686_13_gram175_checked : box27686_13_gram175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram169_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram175_run box27686_13_gram175_left_eq box27686_13_gram175_right_eq box27686_13_gram176_checked box27686_13_gram177_checked

def box27686_13_gram169 : Tree 12 := .split 5 0xa051a341507375a1a471 3 7 (2716152159483) box27686_13_gram170 box27686_13_gram175
private theorem box27686_13_gram169_checked : box27686_13_gram169.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram161_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram169_run box27686_13_gram169_left_eq box27686_13_gram169_right_eq box27686_13_gram170_checked box27686_13_gram175_checked

def box27686_13_gram161 : Tree 12 := .split 3 0xa94197417031 1 10 (136710626180799) box27686_13_gram162 box27686_13_gram169
private theorem box27686_13_gram161_checked : box27686_13_gram161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram151_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram161_run box27686_13_gram161_left_eq box27686_13_gram161_right_eq box27686_13_gram162_checked box27686_13_gram169_checked

def box27686_13_gram151 : Tree 12 := .split 0 0x0 1 7 (-136710626180801) box27686_13_gram152 box27686_13_gram161
theorem box27686_13_gram151_checked : box27686_13_gram151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram127_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram151_run box27686_13_gram151_left_eq box27686_13_gram151_right_eq box27686_13_gram152_checked box27686_13_gram161_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
