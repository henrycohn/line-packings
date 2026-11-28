module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

/-! # Gram checks for row 27686 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_12_gram151_run : box27686_12_gram129_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram129_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram129_right

private def box27686_12_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram129_right 0 0 1 7 (-136392300865727) false).map Grid.toRows)
private def box27686_12_gram151_left : Option (Grid 12) := box27686_12_gram151_leftRows.map Grid.ofRows
private theorem box27686_12_gram151_left_eq : splitChild? row27686Orientation.signs box27686_12_gram129_right 0 0 1 7 (-136392300865727) false = box27686_12_gram151_left := by decide +kernel

private def box27686_12_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram129_right 0 0 1 7 (-136392300865727) true).map Grid.toRows)
private def box27686_12_gram151_right : Option (Grid 12) := box27686_12_gram151_rightRows.map Grid.ofRows
private theorem box27686_12_gram151_right_eq : splitChild? row27686Orientation.signs box27686_12_gram129_right 0 0 1 7 (-136392300865727) true = box27686_12_gram151_right := by decide +kernel

private def box27686_12_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram151_left.bind (run row27686Orientation.signs 9 0x90739740a9749574507375a1974175317031))).map Grid.toRows)
private def box27686_12_gram152_run0 : Option (Grid 12) := box27686_12_gram152_run0Rows.map Grid.ofRows
private theorem box27686_12_gram152_run0_eq : (box27686_12_gram151_left.bind (run row27686Orientation.signs 9 0x90739740a9749574507375a1974175317031)) = box27686_12_gram152_run0 := by decide +kernel

private theorem box27686_12_gram152_run : box27686_12_gram151_left.bind (run row27686Orientation.signs 9 0x90739740a9749574507375a1974175317031) = box27686_12_gram152_run0 :=
  box27686_12_gram152_run0_eq

private def box27686_12_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram152_run0 0 0 1 10 (136392300865726) false).map Grid.toRows)
private def box27686_12_gram152_left : Option (Grid 12) := box27686_12_gram152_leftRows.map Grid.ofRows
private theorem box27686_12_gram152_left_eq : splitChild? row27686Orientation.signs box27686_12_gram152_run0 0 0 1 10 (136392300865726) false = box27686_12_gram152_left := by decide +kernel

private def box27686_12_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram152_run0 0 0 1 10 (136392300865726) true).map Grid.toRows)
private def box27686_12_gram152_right : Option (Grid 12) := box27686_12_gram152_rightRows.map Grid.ofRows
private theorem box27686_12_gram152_right_eq : splitChild? row27686Orientation.signs box27686_12_gram152_run0 0 0 1 10 (136392300865726) true = box27686_12_gram152_right := by decide +kernel

private def box27686_12_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram152_left.bind (run row27686Orientation.signs 3 0xa341a471a051))).map Grid.toRows)
private def box27686_12_gram153_run0 : Option (Grid 12) := box27686_12_gram153_run0Rows.map Grid.ofRows
private theorem box27686_12_gram153_run0_eq : (box27686_12_gram152_left.bind (run row27686Orientation.signs 3 0xa341a471a051)) = box27686_12_gram153_run0 := by decide +kernel

private theorem box27686_12_gram153_run : box27686_12_gram152_left.bind (run row27686Orientation.signs 3 0xa341a471a051) = box27686_12_gram153_run0 :=
  box27686_12_gram153_run0_eq

private def box27686_12_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram153_run0 0 0 3 7 (2293395587369) false).map Grid.toRows)
private def box27686_12_gram153_left : Option (Grid 12) := box27686_12_gram153_leftRows.map Grid.ofRows
private theorem box27686_12_gram153_left_eq : splitChild? row27686Orientation.signs box27686_12_gram153_run0 0 0 3 7 (2293395587369) false = box27686_12_gram153_left := by decide +kernel

private def box27686_12_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram153_run0 0 0 3 7 (2293395587369) true).map Grid.toRows)
private def box27686_12_gram153_right : Option (Grid 12) := box27686_12_gram153_rightRows.map Grid.ofRows
private theorem box27686_12_gram153_right_eq : splitChild? row27686Orientation.signs box27686_12_gram153_run0 0 0 3 7 (2293395587369) true = box27686_12_gram153_right := by decide +kernel

private def box27686_12_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram153_left.bind (run row27686Orientation.signs 32 0xa097a094a983a341a490987087a38793a983a341a4909870a9408793a9839073807380919870974087a3917390738073a341a0414031974087a3a37143717031))).map Grid.toRows)
private def box27686_12_gram154_run0 : Option (Grid 12) := box27686_12_gram154_run0Rows.map Grid.ofRows
private theorem box27686_12_gram154_run0_eq : (box27686_12_gram153_left.bind (run row27686Orientation.signs 32 0xa097a094a983a341a490987087a38793a983a341a4909870a9408793a9839073807380919870974087a3917390738073a341a0414031974087a3a37143717031)) = box27686_12_gram154_run0 := by decide +kernel

private theorem box27686_12_gram154_run : box27686_12_gram153_left.bind (run row27686Orientation.signs 32 0xa097a094a983a341a490987087a38793a983a341a4909870a9408793a9839073807380919870974087a3917390738073a341a0414031974087a3a37143717031) = box27686_12_gram154_run0 :=
  box27686_12_gram154_run0_eq

def box27686_12_gram154 : Tree 12 := .close 32 0xa097a094a983a341a490987087a38793a983a341a4909870a9408793a9839073807380919870974087a3917390738073a341a0414031974087a3a37143717031
private theorem box27686_12_gram154_checked : box27686_12_gram154.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram153_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram154_run (by decide +kernel)

private def box27686_12_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram153_right.bind (run row27686Orientation.signs 23 0x73a88793a341a49098708793a983907380739870a940974087a3a07390738073a3414031a37087a3a37143717031))).map Grid.toRows)
private def box27686_12_gram155_run0 : Option (Grid 12) := box27686_12_gram155_run0Rows.map Grid.ofRows
private theorem box27686_12_gram155_run0_eq : (box27686_12_gram153_right.bind (run row27686Orientation.signs 23 0x73a88793a341a49098708793a983907380739870a940974087a3a07390738073a3414031a37087a3a37143717031)) = box27686_12_gram155_run0 := by decide +kernel

private theorem box27686_12_gram155_run : box27686_12_gram153_right.bind (run row27686Orientation.signs 23 0x73a88793a341a49098708793a983907380739870a940974087a3a07390738073a3414031a37087a3a37143717031) = box27686_12_gram155_run0 :=
  box27686_12_gram155_run0_eq

def box27686_12_gram155 : Tree 12 := .close 23 0x73a88793a341a49098708793a983907380739870a940974087a3a07390738073a3414031a37087a3a37143717031
private theorem box27686_12_gram155_checked : box27686_12_gram155.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram153_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram155_run (by decide +kernel)

def box27686_12_gram153 : Tree 12 := .split 3 0xa341a471a051 3 7 (2293395587369) box27686_12_gram154 box27686_12_gram155
private theorem box27686_12_gram153_checked : box27686_12_gram153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram152_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram153_run box27686_12_gram153_left_eq box27686_12_gram153_right_eq box27686_12_gram154_checked box27686_12_gram155_checked

private def box27686_12_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram152_right.bind (run row27686Orientation.signs 7 0x87a380a3a341a04175a1a471a051))).map Grid.toRows)
private def box27686_12_gram156_run0 : Option (Grid 12) := box27686_12_gram156_run0Rows.map Grid.ofRows
private theorem box27686_12_gram156_run0_eq : (box27686_12_gram152_right.bind (run row27686Orientation.signs 7 0x87a380a3a341a04175a1a471a051)) = box27686_12_gram156_run0 := by decide +kernel

private theorem box27686_12_gram156_run : box27686_12_gram152_right.bind (run row27686Orientation.signs 7 0x87a380a3a341a04175a1a471a051) = box27686_12_gram156_run0 :=
  box27686_12_gram156_run0_eq

private def box27686_12_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram156_run0 0 0 3 7 (2293395587369) false).map Grid.toRows)
private def box27686_12_gram156_left : Option (Grid 12) := box27686_12_gram156_leftRows.map Grid.ofRows
private theorem box27686_12_gram156_left_eq : splitChild? row27686Orientation.signs box27686_12_gram156_run0 0 0 3 7 (2293395587369) false = box27686_12_gram156_left := by decide +kernel

private def box27686_12_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram156_run0 0 0 3 7 (2293395587369) true).map Grid.toRows)
private def box27686_12_gram156_right : Option (Grid 12) := box27686_12_gram156_rightRows.map Grid.ofRows
private theorem box27686_12_gram156_right_eq : splitChild? row27686Orientation.signs box27686_12_gram156_run0 0 0 3 7 (2293395587369) true = box27686_12_gram156_right := by decide +kernel

private def box27686_12_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram156_left.bind (run row27686Orientation.signs 8 0x85a7879398709740879387a370319870))).map Grid.toRows)
private def box27686_12_gram157_run0 : Option (Grid 12) := box27686_12_gram157_run0Rows.map Grid.ofRows
private theorem box27686_12_gram157_run0_eq : (box27686_12_gram156_left.bind (run row27686Orientation.signs 8 0x85a7879398709740879387a370319870)) = box27686_12_gram157_run0 := by decide +kernel

private theorem box27686_12_gram157_run : box27686_12_gram156_left.bind (run row27686Orientation.signs 8 0x85a7879398709740879387a370319870) = box27686_12_gram157_run0 :=
  box27686_12_gram157_run0_eq

private def box27686_12_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram157_run0 0 0 1 7 (-148025120143702) false).map Grid.toRows)
private def box27686_12_gram157_left : Option (Grid 12) := box27686_12_gram157_leftRows.map Grid.ofRows
private theorem box27686_12_gram157_left_eq : splitChild? row27686Orientation.signs box27686_12_gram157_run0 0 0 1 7 (-148025120143702) false = box27686_12_gram157_left := by decide +kernel

private def box27686_12_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram157_run0 0 0 1 7 (-148025120143702) true).map Grid.toRows)
private def box27686_12_gram157_right : Option (Grid 12) := box27686_12_gram157_rightRows.map Grid.ofRows
private theorem box27686_12_gram157_right_eq : splitChild? row27686Orientation.signs box27686_12_gram157_run0 0 0 1 7 (-148025120143702) true = box27686_12_gram157_right := by decide +kernel

private def box27686_12_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram157_left.bind (run row27686Orientation.signs 5 0x73a8a37575a153717531))).map Grid.toRows)
private def box27686_12_gram158_run0 : Option (Grid 12) := box27686_12_gram158_run0Rows.map Grid.ofRows
private theorem box27686_12_gram158_run0_eq : (box27686_12_gram157_left.bind (run row27686Orientation.signs 5 0x73a8a37575a153717531)) = box27686_12_gram158_run0 := by decide +kernel

private theorem box27686_12_gram158_run : box27686_12_gram157_left.bind (run row27686Orientation.signs 5 0x73a8a37575a153717531) = box27686_12_gram158_run0 :=
  box27686_12_gram158_run0_eq

def box27686_12_gram158 : Tree 12 := .close 5 0x73a8a37575a153717531
private theorem box27686_12_gram158_checked : box27686_12_gram158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram157_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram158_run (by decide +kernel)

private def box27686_12_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram157_right.bind (run row27686Orientation.signs 32 0xb9a8ba98ba85a9839853a94085b995b8b5989873b57395738573a0739073974095b8b7a8b398a38785a48793849398738573547140319870974087a375a1a471a37143717031))).map Grid.toRows)
private def box27686_12_gram159_run0 : Option (Grid 12) := box27686_12_gram159_run0Rows.map Grid.ofRows
private theorem box27686_12_gram159_run0_eq : (box27686_12_gram157_right.bind (run row27686Orientation.signs 32 0xb9a8ba98ba85a9839853a94085b995b8b5989873b57395738573a0739073974095b8b7a8b398a38785a48793849398738573547140319870974087a375a1a471a37143717031)) = box27686_12_gram159_run0 := by decide +kernel

private def box27686_12_gram159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram159_run0.bind (run row27686Orientation.signs 3 0xb9a8ba98ba85))).map Grid.toRows)
private def box27686_12_gram159_run32 : Option (Grid 12) := box27686_12_gram159_run32Rows.map Grid.ofRows
private theorem box27686_12_gram159_run32_eq : (box27686_12_gram159_run0.bind (run row27686Orientation.signs 3 0xb9a8ba98ba85)) = box27686_12_gram159_run32 := by decide +kernel

private theorem box27686_12_gram159_run : box27686_12_gram157_right.bind (run row27686Orientation.signs 35 0xb9a8ba98ba85a9839853a94085b995b8b5989873b57395738573a0739073974095b8b7a8b398a38785a48793849398738573547140319870974087a375a1a471a37143717031) = box27686_12_gram159_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0xb9a8ba98ba85a9839853a94085b995b8b5989873b57395738573a0739073974095b8b7a8b398a38785a48793849398738573547140319870974087a375a1a471a37143717031 box27686_12_gram159_run0_eq (box27686_12_gram159_run32_eq)

def box27686_12_gram159 : Tree 12 := .close 35 0xb9a8ba98ba85a9839853a94085b995b8b5989873b57395738573a0739073974095b8b7a8b398a38785a48793849398738573547140319870974087a375a1a471a37143717031
private theorem box27686_12_gram159_checked : box27686_12_gram159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram157_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram159_run (by decide +kernel)

def box27686_12_gram157 : Tree 12 := .split 8 0x85a7879398709740879387a370319870 1 7 (-148025120143702) box27686_12_gram158 box27686_12_gram159
private theorem box27686_12_gram157_checked : box27686_12_gram157.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram156_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram157_run box27686_12_gram157_left_eq box27686_12_gram157_right_eq box27686_12_gram158_checked box27686_12_gram159_checked

private def box27686_12_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram156_right.bind (run row27686Orientation.signs 32 0x87a575a38793857353717531a37073a885a7a387a37587a375a38793a341a4909870a940974087a3a983a0739073a351403198709740a37587a387939073807353714371753170319870))).map Grid.toRows)
private def box27686_12_gram160_run0 : Option (Grid 12) := box27686_12_gram160_run0Rows.map Grid.ofRows
private theorem box27686_12_gram160_run0_eq : (box27686_12_gram156_right.bind (run row27686Orientation.signs 32 0x87a575a38793857353717531a37073a885a7a387a37587a375a38793a341a4909870a940974087a3a983a0739073a351403198709740a37587a387939073807353714371753170319870)) = box27686_12_gram160_run0 := by decide +kernel

private def box27686_12_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram160_run0.bind (run row27686Orientation.signs 5 0x87a575a3879385735371))).map Grid.toRows)
private def box27686_12_gram160_run32 : Option (Grid 12) := box27686_12_gram160_run32Rows.map Grid.ofRows
private theorem box27686_12_gram160_run32_eq : (box27686_12_gram160_run0.bind (run row27686Orientation.signs 5 0x87a575a3879385735371)) = box27686_12_gram160_run32 := by decide +kernel

private theorem box27686_12_gram160_run : box27686_12_gram156_right.bind (run row27686Orientation.signs 37 0x87a575a38793857353717531a37073a885a7a387a37587a375a38793a341a4909870a940974087a3a983a0739073a351403198709740a37587a387939073807353714371753170319870) = box27686_12_gram160_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x87a575a38793857353717531a37073a885a7a387a37587a375a38793a341a4909870a940974087a3a983a0739073a351403198709740a37587a387939073807353714371753170319870 box27686_12_gram160_run0_eq (box27686_12_gram160_run32_eq)

def box27686_12_gram160 : Tree 12 := .close 37 0x87a575a38793857353717531a37073a885a7a387a37587a375a38793a341a4909870a940974087a3a983a0739073a351403198709740a37587a387939073807353714371753170319870
private theorem box27686_12_gram160_checked : box27686_12_gram160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram156_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram160_run (by decide +kernel)

def box27686_12_gram156 : Tree 12 := .split 7 0x87a380a3a341a04175a1a471a051 3 7 (2293395587369) box27686_12_gram157 box27686_12_gram160
private theorem box27686_12_gram156_checked : box27686_12_gram156.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram152_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram156_run box27686_12_gram156_left_eq box27686_12_gram156_right_eq box27686_12_gram157_checked box27686_12_gram160_checked

def box27686_12_gram152 : Tree 12 := .split 9 0x90739740a9749574507375a1974175317031 1 10 (136392300865726) box27686_12_gram153 box27686_12_gram156
private theorem box27686_12_gram152_checked : box27686_12_gram152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram151_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram152_run box27686_12_gram152_left_eq box27686_12_gram152_right_eq box27686_12_gram153_checked box27686_12_gram156_checked

private def box27686_12_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram151_right.bind (run row27686Orientation.signs 3 0xa94197419541))).map Grid.toRows)
private def box27686_12_gram161_run0 : Option (Grid 12) := box27686_12_gram161_run0Rows.map Grid.ofRows
private theorem box27686_12_gram161_run0_eq : (box27686_12_gram151_right.bind (run row27686Orientation.signs 3 0xa94197419541)) = box27686_12_gram161_run0 := by decide +kernel

private theorem box27686_12_gram161_run : box27686_12_gram151_right.bind (run row27686Orientation.signs 3 0xa94197419541) = box27686_12_gram161_run0 :=
  box27686_12_gram161_run0_eq

private def box27686_12_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram161_run0 0 0 1 10 (136392300865726) false).map Grid.toRows)
private def box27686_12_gram161_left : Option (Grid 12) := box27686_12_gram161_leftRows.map Grid.ofRows
private theorem box27686_12_gram161_left_eq : splitChild? row27686Orientation.signs box27686_12_gram161_run0 0 0 1 10 (136392300865726) false = box27686_12_gram161_left := by decide +kernel

private def box27686_12_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram161_run0 0 0 1 10 (136392300865726) true).map Grid.toRows)
private def box27686_12_gram161_right : Option (Grid 12) := box27686_12_gram161_rightRows.map Grid.ofRows
private theorem box27686_12_gram161_right_eq : splitChild? row27686Orientation.signs box27686_12_gram161_run0 0 0 1 10 (136392300865726) true = box27686_12_gram161_right := by decide +kernel

private def box27686_12_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram161_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_12_gram162_run0 : Option (Grid 12) := box27686_12_gram162_run0Rows.map Grid.ofRows
private theorem box27686_12_gram162_run0_eq : (box27686_12_gram161_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_12_gram162_run0 := by decide +kernel

private theorem box27686_12_gram162_run : box27686_12_gram161_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_12_gram162_run0 :=
  box27686_12_gram162_run0_eq

private def box27686_12_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram162_run0 0 0 3 7 (2293395587369) false).map Grid.toRows)
private def box27686_12_gram162_left : Option (Grid 12) := box27686_12_gram162_leftRows.map Grid.ofRows
private theorem box27686_12_gram162_left_eq : splitChild? row27686Orientation.signs box27686_12_gram162_run0 0 0 3 7 (2293395587369) false = box27686_12_gram162_left := by decide +kernel

private def box27686_12_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram162_run0 0 0 3 7 (2293395587369) true).map Grid.toRows)
private def box27686_12_gram162_right : Option (Grid 12) := box27686_12_gram162_rightRows.map Grid.ofRows
private theorem box27686_12_gram162_right_eq : splitChild? row27686Orientation.signs box27686_12_gram162_run0 0 0 3 7 (2293395587369) true = box27686_12_gram162_right := by decide +kernel

private def box27686_12_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram162_left.bind (run row27686Orientation.signs 32 0x84a787938493984084a787938493984084a787938493984084a787938493984084a787938493984084a787938493984084a7879384939840974084a787939073809184939173807398719740914087a391739073a34140319740a37143717031))).map Grid.toRows)
private def box27686_12_gram163_run0 : Option (Grid 12) := box27686_12_gram163_run0Rows.map Grid.ofRows
private theorem box27686_12_gram163_run0_eq : (box27686_12_gram162_left.bind (run row27686Orientation.signs 32 0x84a787938493984084a787938493984084a787938493984084a787938493984084a787938493984084a787938493984084a7879384939840974084a787939073809184939173807398719740914087a391739073a34140319740a37143717031)) = box27686_12_gram163_run0 := by decide +kernel

private def box27686_12_gram163_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram163_run0.bind (run row27686Orientation.signs 16 0x84a787938493984084a787938493984084a787938493984084a7879384939840))).map Grid.toRows)
private def box27686_12_gram163_run32 : Option (Grid 12) := box27686_12_gram163_run32Rows.map Grid.ofRows
private theorem box27686_12_gram163_run32_eq : (box27686_12_gram163_run0.bind (run row27686Orientation.signs 16 0x84a787938493984084a787938493984084a787938493984084a7879384939840)) = box27686_12_gram163_run32 := by decide +kernel

private theorem box27686_12_gram163_run : box27686_12_gram162_left.bind (run row27686Orientation.signs 48 0x84a787938493984084a787938493984084a787938493984084a787938493984084a787938493984084a787938493984084a7879384939840974084a787939073809184939173807398719740914087a391739073a34140319740a37143717031) = box27686_12_gram163_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x84a787938493984084a787938493984084a787938493984084a787938493984084a787938493984084a787938493984084a7879384939840974084a787939073809184939173807398719740914087a391739073a34140319740a37143717031 box27686_12_gram163_run0_eq (box27686_12_gram163_run32_eq)

private def box27686_12_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram163_run32 0 0 1 7 (-124759481587752) false).map Grid.toRows)
private def box27686_12_gram163_left : Option (Grid 12) := box27686_12_gram163_leftRows.map Grid.ofRows
private theorem box27686_12_gram163_left_eq : splitChild? row27686Orientation.signs box27686_12_gram163_run32 0 0 1 7 (-124759481587752) false = box27686_12_gram163_left := by decide +kernel

private def box27686_12_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram163_run32 0 0 1 7 (-124759481587752) true).map Grid.toRows)
private def box27686_12_gram163_right : Option (Grid 12) := box27686_12_gram163_rightRows.map Grid.ofRows
private theorem box27686_12_gram163_right_eq : splitChild? row27686Orientation.signs box27686_12_gram163_run32 0 0 1 7 (-124759481587752) true = box27686_12_gram163_right := by decide +kernel

private def box27686_12_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram163_left.bind (run row27686Orientation.signs 13 0x87a0873080a7a09480a38793a983a0739073a471a37170319840))).map Grid.toRows)
private def box27686_12_gram164_run0 : Option (Grid 12) := box27686_12_gram164_run0Rows.map Grid.ofRows
private theorem box27686_12_gram164_run0_eq : (box27686_12_gram163_left.bind (run row27686Orientation.signs 13 0x87a0873080a7a09480a38793a983a0739073a471a37170319840)) = box27686_12_gram164_run0 := by decide +kernel

private theorem box27686_12_gram164_run : box27686_12_gram163_left.bind (run row27686Orientation.signs 13 0x87a0873080a7a09480a38793a983a0739073a471a37170319840) = box27686_12_gram164_run0 :=
  box27686_12_gram164_run0_eq

def box27686_12_gram164 : Tree 12 := .close 13 0x87a0873080a7a09480a38793a983a0739073a471a37170319840
private theorem box27686_12_gram164_checked : box27686_12_gram164.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram163_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram164_run (by decide +kernel)

private def box27686_12_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram163_right.bind (run row27686Orientation.signs 14 0xa094a0848493a9839873a0738073984087a3a4718471a37143717031))).map Grid.toRows)
private def box27686_12_gram165_run0 : Option (Grid 12) := box27686_12_gram165_run0Rows.map Grid.ofRows
private theorem box27686_12_gram165_run0_eq : (box27686_12_gram163_right.bind (run row27686Orientation.signs 14 0xa094a0848493a9839873a0738073984087a3a4718471a37143717031)) = box27686_12_gram165_run0 := by decide +kernel

private theorem box27686_12_gram165_run : box27686_12_gram163_right.bind (run row27686Orientation.signs 14 0xa094a0848493a9839873a0738073984087a3a4718471a37143717031) = box27686_12_gram165_run0 :=
  box27686_12_gram165_run0_eq

def box27686_12_gram165 : Tree 12 := .close 14 0xa094a0848493a9839873a0738073984087a3a4718471a37143717031
private theorem box27686_12_gram165_checked : box27686_12_gram165.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram163_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram165_run (by decide +kernel)

def box27686_12_gram163 : Tree 12 := .split 48 0x84a787938493984084a787938493984084a787938493984084a787938493984084a787938493984084a787938493984084a7879384939840974084a787939073809184939173807398719740914087a391739073a34140319740a37143717031 1 7 (-124759481587752) box27686_12_gram164 box27686_12_gram165
private theorem box27686_12_gram163_checked : box27686_12_gram163.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram162_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram163_run box27686_12_gram163_left_eq box27686_12_gram163_right_eq box27686_12_gram164_checked box27686_12_gram165_checked

private theorem box27686_12_gram166_run : box27686_12_gram162_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram162_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram162_right

private def box27686_12_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram162_right 0 0 1 7 (-124759481587752) false).map Grid.toRows)
private def box27686_12_gram166_left : Option (Grid 12) := box27686_12_gram166_leftRows.map Grid.ofRows
private theorem box27686_12_gram166_left_eq : splitChild? row27686Orientation.signs box27686_12_gram162_right 0 0 1 7 (-124759481587752) false = box27686_12_gram166_left := by decide +kernel

private def box27686_12_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram162_right 0 0 1 7 (-124759481587752) true).map Grid.toRows)
private def box27686_12_gram166_right : Option (Grid 12) := box27686_12_gram166_rightRows.map Grid.ofRows
private theorem box27686_12_gram166_right_eq : splitChild? row27686Orientation.signs box27686_12_gram162_right 0 0 1 7 (-124759481587752) true = box27686_12_gram166_right := by decide +kernel

private def box27686_12_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram166_left.bind (run row27686Orientation.signs 14 0xa094a0848493a983a073907380739871974087a3a471a37143717031))).map Grid.toRows)
private def box27686_12_gram167_run0 : Option (Grid 12) := box27686_12_gram167_run0Rows.map Grid.ofRows
private theorem box27686_12_gram167_run0_eq : (box27686_12_gram166_left.bind (run row27686Orientation.signs 14 0xa094a0848493a983a073907380739871974087a3a471a37143717031)) = box27686_12_gram167_run0 := by decide +kernel

private theorem box27686_12_gram167_run : box27686_12_gram166_left.bind (run row27686Orientation.signs 14 0xa094a0848493a983a073907380739871974087a3a471a37143717031) = box27686_12_gram167_run0 :=
  box27686_12_gram167_run0_eq

def box27686_12_gram167 : Tree 12 := .close 14 0xa094a0848493a983a073907380739871974087a3a471a37143717031
private theorem box27686_12_gram167_checked : box27686_12_gram167.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram166_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram167_run (by decide +kernel)

private def box27686_12_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram166_right.bind (run row27686Orientation.signs 14 0xa094a0848493a9839873a07380739871974087a3a471a37143717031))).map Grid.toRows)
private def box27686_12_gram168_run0 : Option (Grid 12) := box27686_12_gram168_run0Rows.map Grid.ofRows
private theorem box27686_12_gram168_run0_eq : (box27686_12_gram166_right.bind (run row27686Orientation.signs 14 0xa094a0848493a9839873a07380739871974087a3a471a37143717031)) = box27686_12_gram168_run0 := by decide +kernel

private theorem box27686_12_gram168_run : box27686_12_gram166_right.bind (run row27686Orientation.signs 14 0xa094a0848493a9839873a07380739871974087a3a471a37143717031) = box27686_12_gram168_run0 :=
  box27686_12_gram168_run0_eq

def box27686_12_gram168 : Tree 12 := .close 14 0xa094a0848493a9839873a07380739871974087a3a471a37143717031
private theorem box27686_12_gram168_checked : box27686_12_gram168.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram166_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram168_run (by decide +kernel)

def box27686_12_gram166 : Tree 12 := .split 0 0x0 1 7 (-124759481587752) box27686_12_gram167 box27686_12_gram168
private theorem box27686_12_gram166_checked : box27686_12_gram166.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram162_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram166_run box27686_12_gram166_left_eq box27686_12_gram166_right_eq box27686_12_gram167_checked box27686_12_gram168_checked

def box27686_12_gram162 : Tree 12 := .split 1 0xa471 3 7 (2293395587369) box27686_12_gram163 box27686_12_gram166
private theorem box27686_12_gram162_checked : box27686_12_gram162.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram161_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram162_run box27686_12_gram162_left_eq box27686_12_gram162_right_eq box27686_12_gram163_checked box27686_12_gram166_checked

private def box27686_12_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram161_right.bind (run row27686Orientation.signs 3 0xa34175a1a471))).map Grid.toRows)
private def box27686_12_gram169_run0 : Option (Grid 12) := box27686_12_gram169_run0Rows.map Grid.ofRows
private theorem box27686_12_gram169_run0_eq : (box27686_12_gram161_right.bind (run row27686Orientation.signs 3 0xa34175a1a471)) = box27686_12_gram169_run0 := by decide +kernel

private theorem box27686_12_gram169_run : box27686_12_gram161_right.bind (run row27686Orientation.signs 3 0xa34175a1a471) = box27686_12_gram169_run0 :=
  box27686_12_gram169_run0_eq

private def box27686_12_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram169_run0 0 0 3 7 (2293395587369) false).map Grid.toRows)
private def box27686_12_gram169_left : Option (Grid 12) := box27686_12_gram169_leftRows.map Grid.ofRows
private theorem box27686_12_gram169_left_eq : splitChild? row27686Orientation.signs box27686_12_gram169_run0 0 0 3 7 (2293395587369) false = box27686_12_gram169_left := by decide +kernel

private def box27686_12_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram169_run0 0 0 3 7 (2293395587369) true).map Grid.toRows)
private def box27686_12_gram169_right : Option (Grid 12) := box27686_12_gram169_rightRows.map Grid.ofRows
private theorem box27686_12_gram169_right_eq : splitChild? row27686Orientation.signs box27686_12_gram169_run0 0 0 3 7 (2293395587369) true = box27686_12_gram169_right := by decide +kernel

private def box27686_12_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram169_left.bind (run row27686Orientation.signs 22 0x809184a787938493917380739840974084a787a387938493907380739871a3414031974087a3914343717031))).map Grid.toRows)
private def box27686_12_gram170_run0 : Option (Grid 12) := box27686_12_gram170_run0Rows.map Grid.ofRows
private theorem box27686_12_gram170_run0_eq : (box27686_12_gram169_left.bind (run row27686Orientation.signs 22 0x809184a787938493917380739840974084a787a387938493907380739871a3414031974087a3914343717031)) = box27686_12_gram170_run0 := by decide +kernel

private theorem box27686_12_gram170_run : box27686_12_gram169_left.bind (run row27686Orientation.signs 22 0x809184a787938493917380739840974084a787a387938493907380739871a3414031974087a3914343717031) = box27686_12_gram170_run0 :=
  box27686_12_gram170_run0_eq

private def box27686_12_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram170_run0 0 0 1 7 (-124759481587752) false).map Grid.toRows)
private def box27686_12_gram170_left : Option (Grid 12) := box27686_12_gram170_leftRows.map Grid.ofRows
private theorem box27686_12_gram170_left_eq : splitChild? row27686Orientation.signs box27686_12_gram170_run0 0 0 1 7 (-124759481587752) false = box27686_12_gram170_left := by decide +kernel

private def box27686_12_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram170_run0 0 0 1 7 (-124759481587752) true).map Grid.toRows)
private def box27686_12_gram170_right : Option (Grid 12) := box27686_12_gram170_rightRows.map Grid.ofRows
private theorem box27686_12_gram170_right_eq : splitChild? row27686Orientation.signs box27686_12_gram170_run0 0 0 1 7 (-124759481587752) true = box27686_12_gram170_right := by decide +kernel

private def box27686_12_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram170_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b198b19391738173b3988793987352733270a9409840974084a787a387938493a07390738073a471a37170319840))).map Grid.toRows)
private def box27686_12_gram171_run0 : Option (Grid 12) := box27686_12_gram171_run0Rows.map Grid.ofRows
private theorem box27686_12_gram171_run0_eq : (box27686_12_gram170_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b198b19391738173b3988793987352733270a9409840974084a787a387938493a07390738073a471a37170319840)) = box27686_12_gram171_run0 := by decide +kernel

private theorem box27686_12_gram171_run : box27686_12_gram170_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b198b19391738173b3988793987352733270a9409840974084a787a387938493a07390738073a471a37170319840) = box27686_12_gram171_run0 :=
  box27686_12_gram171_run0_eq

def box27686_12_gram171 : Tree 12 := .close 32 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b198b19391738173b3988793987352733270a9409840974084a787a387938493a07390738073a471a37170319840
private theorem box27686_12_gram171_checked : box27686_12_gram171.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram170_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram171_run (by decide +kernel)

private def box27686_12_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram170_right.bind (run row27686Orientation.signs 24 0xb39887939873917397408793907380735073403132709840974084a787a38793849390738073a471a371437170319840))).map Grid.toRows)
private def box27686_12_gram172_run0 : Option (Grid 12) := box27686_12_gram172_run0Rows.map Grid.ofRows
private theorem box27686_12_gram172_run0_eq : (box27686_12_gram170_right.bind (run row27686Orientation.signs 24 0xb39887939873917397408793907380735073403132709840974084a787a38793849390738073a471a371437170319840)) = box27686_12_gram172_run0 := by decide +kernel

private theorem box27686_12_gram172_run : box27686_12_gram170_right.bind (run row27686Orientation.signs 24 0xb39887939873917397408793907380735073403132709840974084a787a38793849390738073a471a371437170319840) = box27686_12_gram172_run0 :=
  box27686_12_gram172_run0_eq

private def box27686_12_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram172_run0 0 0 1 10 (148025120143701) false).map Grid.toRows)
private def box27686_12_gram172_left : Option (Grid 12) := box27686_12_gram172_leftRows.map Grid.ofRows
private theorem box27686_12_gram172_left_eq : splitChild? row27686Orientation.signs box27686_12_gram172_run0 0 0 1 10 (148025120143701) false = box27686_12_gram172_left := by decide +kernel

private def box27686_12_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram172_run0 0 0 1 10 (148025120143701) true).map Grid.toRows)
private def box27686_12_gram172_right : Option (Grid 12) := box27686_12_gram172_rightRows.map Grid.ofRows
private theorem box27686_12_gram172_right_eq : splitChild? row27686Orientation.signs box27686_12_gram172_run0 0 0 1 10 (148025120143701) true = box27686_12_gram172_right := by decide +kernel

private def box27686_12_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram172_left.bind (run row27686Orientation.signs 12 0xa87387a0a370873073a880a7a094a983a471a371a051a341))).map Grid.toRows)
private def box27686_12_gram173_run0 : Option (Grid 12) := box27686_12_gram173_run0Rows.map Grid.ofRows
private theorem box27686_12_gram173_run0_eq : (box27686_12_gram172_left.bind (run row27686Orientation.signs 12 0xa87387a0a370873073a880a7a094a983a471a371a051a341)) = box27686_12_gram173_run0 := by decide +kernel

private theorem box27686_12_gram173_run : box27686_12_gram172_left.bind (run row27686Orientation.signs 12 0xa87387a0a370873073a880a7a094a983a471a371a051a341) = box27686_12_gram173_run0 :=
  box27686_12_gram173_run0_eq

def box27686_12_gram173 : Tree 12 := .close 12 0xa87387a0a370873073a880a7a094a983a471a371a051a341
private theorem box27686_12_gram173_checked : box27686_12_gram173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram172_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram173_run (by decide +kernel)

private def box27686_12_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram172_right.bind (run row27686Orientation.signs 23 0xb753b732b3a9a9b8b7a8b265b573ba81b781a940b7a8b398b198b19398735273817387a375a1a471a371a051a041))).map Grid.toRows)
private def box27686_12_gram174_run0 : Option (Grid 12) := box27686_12_gram174_run0Rows.map Grid.ofRows
private theorem box27686_12_gram174_run0_eq : (box27686_12_gram172_right.bind (run row27686Orientation.signs 23 0xb753b732b3a9a9b8b7a8b265b573ba81b781a940b7a8b398b198b19398735273817387a375a1a471a371a051a041)) = box27686_12_gram174_run0 := by decide +kernel

private theorem box27686_12_gram174_run : box27686_12_gram172_right.bind (run row27686Orientation.signs 23 0xb753b732b3a9a9b8b7a8b265b573ba81b781a940b7a8b398b198b19398735273817387a375a1a471a371a051a041) = box27686_12_gram174_run0 :=
  box27686_12_gram174_run0_eq

def box27686_12_gram174 : Tree 12 := .close 23 0xb753b732b3a9a9b8b7a8b265b573ba81b781a940b7a8b398b198b19398735273817387a375a1a471a371a051a041
private theorem box27686_12_gram174_checked : box27686_12_gram174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram172_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram174_run (by decide +kernel)

def box27686_12_gram172 : Tree 12 := .split 24 0xb39887939873917397408793907380735073403132709840974084a787a38793849390738073a471a371437170319840 1 10 (148025120143701) box27686_12_gram173 box27686_12_gram174
private theorem box27686_12_gram172_checked : box27686_12_gram172.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram170_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram172_run box27686_12_gram172_left_eq box27686_12_gram172_right_eq box27686_12_gram173_checked box27686_12_gram174_checked

def box27686_12_gram170 : Tree 12 := .split 22 0x809184a787938493917380739840974084a787a387938493907380739871a3414031974087a3914343717031 1 7 (-124759481587752) box27686_12_gram171 box27686_12_gram172
private theorem box27686_12_gram170_checked : box27686_12_gram170.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram169_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram170_run box27686_12_gram170_left_eq box27686_12_gram170_right_eq box27686_12_gram171_checked box27686_12_gram172_checked

private def box27686_12_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram169_right.bind (run row27686Orientation.signs 7 0x95738573a051974087a350737031))).map Grid.toRows)
private def box27686_12_gram175_run0 : Option (Grid 12) := box27686_12_gram175_run0Rows.map Grid.ofRows
private theorem box27686_12_gram175_run0_eq : (box27686_12_gram169_right.bind (run row27686Orientation.signs 7 0x95738573a051974087a350737031)) = box27686_12_gram175_run0 := by decide +kernel

private theorem box27686_12_gram175_run : box27686_12_gram169_right.bind (run row27686Orientation.signs 7 0x95738573a051974087a350737031) = box27686_12_gram175_run0 :=
  box27686_12_gram175_run0_eq

private def box27686_12_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram175_run0 0 0 1 7 (-124759481587752) false).map Grid.toRows)
private def box27686_12_gram175_left : Option (Grid 12) := box27686_12_gram175_leftRows.map Grid.ofRows
private theorem box27686_12_gram175_left_eq : splitChild? row27686Orientation.signs box27686_12_gram175_run0 0 0 1 7 (-124759481587752) false = box27686_12_gram175_left := by decide +kernel

private def box27686_12_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram175_run0 0 0 1 7 (-124759481587752) true).map Grid.toRows)
private def box27686_12_gram175_right : Option (Grid 12) := box27686_12_gram175_rightRows.map Grid.ofRows
private theorem box27686_12_gram175_right_eq : splitChild? row27686Orientation.signs box27686_12_gram175_run0 0 0 1 7 (-124759481587752) true = box27686_12_gram175_right := by decide +kernel

private def box27686_12_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram175_left.bind (run row27686Orientation.signs 32 0xb783b753875385b9b3a9a9b895b8b7a8ba8185b995b8b19885a4b193b5738573a940b7a8b39884a787938493b7839873957391739840974085a787a38793a07390735471a34140319840974084a787a38793849390738073985375a1a471a3715371437175317031))).map Grid.toRows)
private def box27686_12_gram176_run0 : Option (Grid 12) := box27686_12_gram176_run0Rows.map Grid.ofRows
private theorem box27686_12_gram176_run0_eq : (box27686_12_gram175_left.bind (run row27686Orientation.signs 32 0xb783b753875385b9b3a9a9b895b8b7a8ba8185b995b8b19885a4b193b5738573a940b7a8b39884a787938493b7839873957391739840974085a787a38793a07390735471a34140319840974084a787a38793849390738073985375a1a471a3715371437175317031)) = box27686_12_gram176_run0 := by decide +kernel

private def box27686_12_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram176_run0.bind (run row27686Orientation.signs 20 0xb783b753875385b9b3a9a9b895b8b7a8ba8185b995b8b19885a4b193b5738573a940b7a8b39884a7))).map Grid.toRows)
private def box27686_12_gram176_run32 : Option (Grid 12) := box27686_12_gram176_run32Rows.map Grid.ofRows
private theorem box27686_12_gram176_run32_eq : (box27686_12_gram176_run0.bind (run row27686Orientation.signs 20 0xb783b753875385b9b3a9a9b895b8b7a8ba8185b995b8b19885a4b193b5738573a940b7a8b39884a7)) = box27686_12_gram176_run32 := by decide +kernel

private theorem box27686_12_gram176_run : box27686_12_gram175_left.bind (run row27686Orientation.signs 52 0xb783b753875385b9b3a9a9b895b8b7a8ba8185b995b8b19885a4b193b5738573a940b7a8b39884a787938493b7839873957391739840974085a787a38793a07390735471a34140319840974084a787a38793849390738073985375a1a471a3715371437175317031) = box27686_12_gram176_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0xb783b753875385b9b3a9a9b895b8b7a8ba8185b995b8b19885a4b193b5738573a940b7a8b39884a787938493b7839873957391739840974085a787a38793a07390735471a34140319840974084a787a38793849390738073985375a1a471a3715371437175317031 box27686_12_gram176_run0_eq (box27686_12_gram176_run32_eq)

def box27686_12_gram176 : Tree 12 := .close 52 0xb783b753875385b9b3a9a9b895b8b7a8ba8185b995b8b19885a4b193b5738573a940b7a8b39884a787938493b7839873957391739840974085a787a38793a07390735471a34140319840974084a787a38793849390738073985375a1a471a3715371437175317031
private theorem box27686_12_gram176_checked : box27686_12_gram176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram175_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram176_run (by decide +kernel)

private def box27686_12_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram175_right.bind (run row27686Orientation.signs 14 0xb7839840974084a78793849340313270981080739143a47143717031))).map Grid.toRows)
private def box27686_12_gram177_run0 : Option (Grid 12) := box27686_12_gram177_run0Rows.map Grid.ofRows
private theorem box27686_12_gram177_run0_eq : (box27686_12_gram175_right.bind (run row27686Orientation.signs 14 0xb7839840974084a78793849340313270981080739143a47143717031)) = box27686_12_gram177_run0 := by decide +kernel

private theorem box27686_12_gram177_run : box27686_12_gram175_right.bind (run row27686Orientation.signs 14 0xb7839840974084a78793849340313270981080739143a47143717031) = box27686_12_gram177_run0 :=
  box27686_12_gram177_run0_eq

private def box27686_12_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram177_run0 0 0 1 10 (148025120143701) false).map Grid.toRows)
private def box27686_12_gram177_left : Option (Grid 12) := box27686_12_gram177_leftRows.map Grid.ofRows
private theorem box27686_12_gram177_left_eq : splitChild? row27686Orientation.signs box27686_12_gram177_run0 0 0 1 10 (148025120143701) false = box27686_12_gram177_left := by decide +kernel

private def box27686_12_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram177_run0 0 0 1 10 (148025120143701) true).map Grid.toRows)
private def box27686_12_gram177_right : Option (Grid 12) := box27686_12_gram177_rightRows.map Grid.ofRows
private theorem box27686_12_gram177_right_eq : splitChild? row27686Orientation.signs box27686_12_gram177_run0 0 0 1 10 (148025120143701) true = box27686_12_gram177_right := by decide +kernel

private def box27686_12_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram177_left.bind (run row27686Orientation.signs 6 0xa094a983a073a471a371a341))).map Grid.toRows)
private def box27686_12_gram178_run0 : Option (Grid 12) := box27686_12_gram178_run0Rows.map Grid.ofRows
private theorem box27686_12_gram178_run0_eq : (box27686_12_gram177_left.bind (run row27686Orientation.signs 6 0xa094a983a073a471a371a341)) = box27686_12_gram178_run0 := by decide +kernel

private theorem box27686_12_gram178_run : box27686_12_gram177_left.bind (run row27686Orientation.signs 6 0xa094a983a073a471a371a341) = box27686_12_gram178_run0 :=
  box27686_12_gram178_run0_eq

def box27686_12_gram178 : Tree 12 := .close 6 0xa094a983a073a471a371a341
private theorem box27686_12_gram178_checked : box27686_12_gram178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram177_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram178_run (by decide +kernel)

private def box27686_12_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram177_right.bind (run row27686Orientation.signs 17 0x52b6b2a3b573b3a9b7a8b398a9839873a341a94087a3a273527375a1a471a341a041))).map Grid.toRows)
private def box27686_12_gram179_run0 : Option (Grid 12) := box27686_12_gram179_run0Rows.map Grid.ofRows
private theorem box27686_12_gram179_run0_eq : (box27686_12_gram177_right.bind (run row27686Orientation.signs 17 0x52b6b2a3b573b3a9b7a8b398a9839873a341a94087a3a273527375a1a471a341a041)) = box27686_12_gram179_run0 := by decide +kernel

private theorem box27686_12_gram179_run : box27686_12_gram177_right.bind (run row27686Orientation.signs 17 0x52b6b2a3b573b3a9b7a8b398a9839873a341a94087a3a273527375a1a471a341a041) = box27686_12_gram179_run0 :=
  box27686_12_gram179_run0_eq

def box27686_12_gram179 : Tree 12 := .close 17 0x52b6b2a3b573b3a9b7a8b398a9839873a341a94087a3a273527375a1a471a341a041
private theorem box27686_12_gram179_checked : box27686_12_gram179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram177_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram179_run (by decide +kernel)

def box27686_12_gram177 : Tree 12 := .split 14 0xb7839840974084a78793849340313270981080739143a47143717031 1 10 (148025120143701) box27686_12_gram178 box27686_12_gram179
private theorem box27686_12_gram177_checked : box27686_12_gram177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram175_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram177_run box27686_12_gram177_left_eq box27686_12_gram177_right_eq box27686_12_gram178_checked box27686_12_gram179_checked

def box27686_12_gram175 : Tree 12 := .split 7 0x95738573a051974087a350737031 1 7 (-124759481587752) box27686_12_gram176 box27686_12_gram177
private theorem box27686_12_gram175_checked : box27686_12_gram175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram169_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram175_run box27686_12_gram175_left_eq box27686_12_gram175_right_eq box27686_12_gram176_checked box27686_12_gram177_checked

def box27686_12_gram169 : Tree 12 := .split 3 0xa34175a1a471 3 7 (2293395587369) box27686_12_gram170 box27686_12_gram175
private theorem box27686_12_gram169_checked : box27686_12_gram169.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram161_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram169_run box27686_12_gram169_left_eq box27686_12_gram169_right_eq box27686_12_gram170_checked box27686_12_gram175_checked

def box27686_12_gram161 : Tree 12 := .split 3 0xa94197419541 1 10 (136392300865726) box27686_12_gram162 box27686_12_gram169
private theorem box27686_12_gram161_checked : box27686_12_gram161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram151_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram161_run box27686_12_gram161_left_eq box27686_12_gram161_right_eq box27686_12_gram162_checked box27686_12_gram169_checked

def box27686_12_gram151 : Tree 12 := .split 0 0x0 1 7 (-136392300865727) box27686_12_gram152 box27686_12_gram161
theorem box27686_12_gram151_checked : box27686_12_gram151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram129_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram151_run box27686_12_gram151_left_eq box27686_12_gram151_right_eq box27686_12_gram152_checked box27686_12_gram161_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
