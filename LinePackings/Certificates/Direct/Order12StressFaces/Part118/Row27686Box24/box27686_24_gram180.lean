module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram160_right.bind (run row27686Orientation.signs 3 0x437575a154a1))).map Grid.toRows)
private def box27686_24_gram180_run0 : Option (Grid 12) := box27686_24_gram180_run0Rows.map Grid.ofRows
private theorem box27686_24_gram180_run0_eq : (box27686_24_gram160_right.bind (run row27686Orientation.signs 3 0x437575a154a1)) = box27686_24_gram180_run0 := by decide +kernel

private theorem box27686_24_gram180_run : box27686_24_gram160_right.bind (run row27686Orientation.signs 3 0x437575a154a1) = box27686_24_gram180_run0 :=
  box27686_24_gram180_run0_eq

private def box27686_24_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram180_run0 0 0 1 7 (-139554158969716) false).map Grid.toRows)
private def box27686_24_gram180_left : Option (Grid 12) := box27686_24_gram180_leftRows.map Grid.ofRows
private theorem box27686_24_gram180_left_eq : splitChild? row27686Orientation.signs box27686_24_gram180_run0 0 0 1 7 (-139554158969716) false = box27686_24_gram180_left := by decide +kernel

private def box27686_24_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram180_run0 0 0 1 7 (-139554158969716) true).map Grid.toRows)
private def box27686_24_gram180_right : Option (Grid 12) := box27686_24_gram180_rightRows.map Grid.ofRows
private theorem box27686_24_gram180_right_eq : splitChild? row27686Orientation.signs box27686_24_gram180_run0 0 0 1 7 (-139554158969716) true = box27686_24_gram180_right := by decide +kernel

private def box27686_24_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram180_left.bind (run row27686Orientation.signs 9 0x974087a3a34140319574a471437197417031))).map Grid.toRows)
private def box27686_24_gram181_run0 : Option (Grid 12) := box27686_24_gram181_run0Rows.map Grid.ofRows
private theorem box27686_24_gram181_run0_eq : (box27686_24_gram180_left.bind (run row27686Orientation.signs 9 0x974087a3a34140319574a471437197417031)) = box27686_24_gram181_run0 := by decide +kernel

private theorem box27686_24_gram181_run : box27686_24_gram180_left.bind (run row27686Orientation.signs 9 0x974087a3a34140319574a471437197417031) = box27686_24_gram181_run0 :=
  box27686_24_gram181_run0_eq

private def box27686_24_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram181_run0 0 0 3 7 (-16201502563272) false).map Grid.toRows)
private def box27686_24_gram181_left : Option (Grid 12) := box27686_24_gram181_leftRows.map Grid.ofRows
private theorem box27686_24_gram181_left_eq : splitChild? row27686Orientation.signs box27686_24_gram181_run0 0 0 3 7 (-16201502563272) false = box27686_24_gram181_left := by decide +kernel

private def box27686_24_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram181_run0 0 0 3 7 (-16201502563272) true).map Grid.toRows)
private def box27686_24_gram181_right : Option (Grid 12) := box27686_24_gram181_rightRows.map Grid.ofRows
private theorem box27686_24_gram181_right_eq : splitChild? row27686Orientation.signs box27686_24_gram181_run0 0 0 3 7 (-16201502563272) true = box27686_24_gram181_right := by decide +kernel

private def box27686_24_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram181_left.bind (run row27686Orientation.signs 14 0x8793907380919870974087a380a3a041403191739073507343717031))).map Grid.toRows)
private def box27686_24_gram182_run0 : Option (Grid 12) := box27686_24_gram182_run0Rows.map Grid.ofRows
private theorem box27686_24_gram182_run0_eq : (box27686_24_gram181_left.bind (run row27686Orientation.signs 14 0x8793907380919870974087a380a3a041403191739073507343717031)) = box27686_24_gram182_run0 := by decide +kernel

private theorem box27686_24_gram182_run : box27686_24_gram181_left.bind (run row27686Orientation.signs 14 0x8793907380919870974087a380a3a041403191739073507343717031) = box27686_24_gram182_run0 :=
  box27686_24_gram182_run0_eq

private def box27686_24_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram182_run0 0 0 1 10 (151587809946824) false).map Grid.toRows)
private def box27686_24_gram182_left : Option (Grid 12) := box27686_24_gram182_leftRows.map Grid.ofRows
private theorem box27686_24_gram182_left_eq : splitChild? row27686Orientation.signs box27686_24_gram182_run0 0 0 1 10 (151587809946824) false = box27686_24_gram182_left := by decide +kernel

private def box27686_24_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram182_run0 0 0 1 10 (151587809946824) true).map Grid.toRows)
private def box27686_24_gram182_right : Option (Grid 12) := box27686_24_gram182_rightRows.map Grid.ofRows
private theorem box27686_24_gram182_right_eq : splitChild? row27686Orientation.signs box27686_24_gram182_run0 0 0 1 10 (151587809946824) true = box27686_24_gram182_right := by decide +kernel

private def box27686_24_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram182_left.bind (run row27686Orientation.signs 10 0xb398987387a3a341a041987087a3a471a051a341))).map Grid.toRows)
private def box27686_24_gram183_run0 : Option (Grid 12) := box27686_24_gram183_run0Rows.map Grid.ofRows
private theorem box27686_24_gram183_run0_eq : (box27686_24_gram182_left.bind (run row27686Orientation.signs 10 0xb398987387a3a341a041987087a3a471a051a341)) = box27686_24_gram183_run0 := by decide +kernel

private theorem box27686_24_gram183_run : box27686_24_gram182_left.bind (run row27686Orientation.signs 10 0xb398987387a3a341a041987087a3a471a051a341) = box27686_24_gram183_run0 :=
  box27686_24_gram183_run0_eq

private def box27686_24_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram183_run0 0 0 1 7 (-150582740089666) false).map Grid.toRows)
private def box27686_24_gram183_left : Option (Grid 12) := box27686_24_gram183_leftRows.map Grid.ofRows
private theorem box27686_24_gram183_left_eq : splitChild? row27686Orientation.signs box27686_24_gram183_run0 0 0 1 7 (-150582740089666) false = box27686_24_gram183_left := by decide +kernel

private def box27686_24_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram183_run0 0 0 1 7 (-150582740089666) true).map Grid.toRows)
private def box27686_24_gram183_right : Option (Grid 12) := box27686_24_gram183_rightRows.map Grid.ofRows
private theorem box27686_24_gram183_right_eq : splitChild? row27686Orientation.signs box27686_24_gram183_run0 0 0 1 7 (-150582740089666) true = box27686_24_gram183_right := by decide +kernel

private def box27686_24_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram183_left.bind (run row27686Orientation.signs 12 0xa9b8ba81a940b198b19398739173a0419740a983a4717031))).map Grid.toRows)
private def box27686_24_gram184_run0 : Option (Grid 12) := box27686_24_gram184_run0Rows.map Grid.ofRows
private theorem box27686_24_gram184_run0_eq : (box27686_24_gram183_left.bind (run row27686Orientation.signs 12 0xa9b8ba81a940b198b19398739173a0419740a983a4717031)) = box27686_24_gram184_run0 := by decide +kernel

private theorem box27686_24_gram184_run : box27686_24_gram183_left.bind (run row27686Orientation.signs 12 0xa9b8ba81a940b198b19398739173a0419740a983a4717031) = box27686_24_gram184_run0 :=
  box27686_24_gram184_run0_eq

def box27686_24_gram184 : Tree 12 := .close 12 0xa9b8ba81a940b198b19398739173a0419740a983a4717031
private theorem box27686_24_gram184_checked : box27686_24_gram184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram183_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram184_run (by decide +kernel)

private def box27686_24_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram183_right.bind (run row27686Orientation.signs 17 0x40a9a9b898739073ba81a041a9409740b19887a3b193a98391738173a471a3717031))).map Grid.toRows)
private def box27686_24_gram185_run0 : Option (Grid 12) := box27686_24_gram185_run0Rows.map Grid.ofRows
private theorem box27686_24_gram185_run0_eq : (box27686_24_gram183_right.bind (run row27686Orientation.signs 17 0x40a9a9b898739073ba81a041a9409740b19887a3b193a98391738173a471a3717031)) = box27686_24_gram185_run0 := by decide +kernel

private theorem box27686_24_gram185_run : box27686_24_gram183_right.bind (run row27686Orientation.signs 17 0x40a9a9b898739073ba81a041a9409740b19887a3b193a98391738173a471a3717031) = box27686_24_gram185_run0 :=
  box27686_24_gram185_run0_eq

def box27686_24_gram185 : Tree 12 := .close 17 0x40a9a9b898739073ba81a041a9409740b19887a3b193a98391738173a471a3717031
private theorem box27686_24_gram185_checked : box27686_24_gram185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram183_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram185_run (by decide +kernel)

def box27686_24_gram183 : Tree 12 := .split 10 0xb398987387a3a341a041987087a3a471a051a341 1 7 (-150582740089666) box27686_24_gram184 box27686_24_gram185
private theorem box27686_24_gram183_checked : box27686_24_gram183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram182_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram183_run box27686_24_gram183_left_eq box27686_24_gram183_right_eq box27686_24_gram184_checked box27686_24_gram185_checked

private def box27686_24_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram182_right.bind (run row27686Orientation.signs 32 0xb197b1a571a4917497a3b783b573b753a341a490b3a9a9b8b7a8b783b573ba81b781b198b19398738173a940b39887a3a9839873a341a041987087a375a1a471a051a341))).map Grid.toRows)
private def box27686_24_gram186_run0 : Option (Grid 12) := box27686_24_gram186_run0Rows.map Grid.ofRows
private theorem box27686_24_gram186_run0_eq : (box27686_24_gram182_right.bind (run row27686Orientation.signs 32 0xb197b1a571a4917497a3b783b573b753a341a490b3a9a9b8b7a8b783b573ba81b781b198b19398738173a940b39887a3a9839873a341a041987087a375a1a471a051a341)) = box27686_24_gram186_run0 := by decide +kernel

private def box27686_24_gram186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram186_run0.bind (run row27686Orientation.signs 2 0xb197b1a5))).map Grid.toRows)
private def box27686_24_gram186_run32 : Option (Grid 12) := box27686_24_gram186_run32Rows.map Grid.ofRows
private theorem box27686_24_gram186_run32_eq : (box27686_24_gram186_run0.bind (run row27686Orientation.signs 2 0xb197b1a5)) = box27686_24_gram186_run32 := by decide +kernel

private theorem box27686_24_gram186_run : box27686_24_gram182_right.bind (run row27686Orientation.signs 34 0xb197b1a571a4917497a3b783b573b753a341a490b3a9a9b8b7a8b783b573ba81b781b198b19398738173a940b39887a3a9839873a341a041987087a375a1a471a051a341) = box27686_24_gram186_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xb197b1a571a4917497a3b783b573b753a341a490b3a9a9b8b7a8b783b573ba81b781b198b19398738173a940b39887a3a9839873a341a041987087a375a1a471a051a341 box27686_24_gram186_run0_eq (box27686_24_gram186_run32_eq)

def box27686_24_gram186 : Tree 12 := .close 34 0xb197b1a571a4917497a3b783b573b753a341a490b3a9a9b8b7a8b783b573ba81b781b198b19398738173a940b39887a3a9839873a341a041987087a375a1a471a051a341
private theorem box27686_24_gram186_checked : box27686_24_gram186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram182_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram186_run (by decide +kernel)

def box27686_24_gram182 : Tree 12 := .split 14 0x8793907380919870974087a380a3a041403191739073507343717031 1 10 (151587809946824) box27686_24_gram183 box27686_24_gram186
private theorem box27686_24_gram182_checked : box27686_24_gram182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram181_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram182_run box27686_24_gram182_left_eq box27686_24_gram182_right_eq box27686_24_gram183_checked box27686_24_gram186_checked

private def box27686_24_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram181_right.bind (run row27686Orientation.signs 13 0x879398708793907380739870974087a391739073807350737031))).map Grid.toRows)
private def box27686_24_gram187_run0 : Option (Grid 12) := box27686_24_gram187_run0Rows.map Grid.ofRows
private theorem box27686_24_gram187_run0_eq : (box27686_24_gram181_right.bind (run row27686Orientation.signs 13 0x879398708793907380739870974087a391739073807350737031)) = box27686_24_gram187_run0 := by decide +kernel

private theorem box27686_24_gram187_run : box27686_24_gram181_right.bind (run row27686Orientation.signs 13 0x879398708793907380739870974087a391739073807350737031) = box27686_24_gram187_run0 :=
  box27686_24_gram187_run0_eq

private def box27686_24_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram187_run0 0 0 1 10 (151587809946824) false).map Grid.toRows)
private def box27686_24_gram187_left : Option (Grid 12) := box27686_24_gram187_leftRows.map Grid.ofRows
private theorem box27686_24_gram187_left_eq : splitChild? row27686Orientation.signs box27686_24_gram187_run0 0 0 1 10 (151587809946824) false = box27686_24_gram187_left := by decide +kernel

private def box27686_24_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram187_run0 0 0 1 10 (151587809946824) true).map Grid.toRows)
private def box27686_24_gram187_right : Option (Grid 12) := box27686_24_gram187_rightRows.map Grid.ofRows
private theorem box27686_24_gram187_right_eq : splitChild? row27686Orientation.signs box27686_24_gram187_run0 0 0 1 10 (151587809946824) true = box27686_24_gram187_right := by decide +kernel

private def box27686_24_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram187_left.bind (run row27686Orientation.signs 6 0xb398987387a3a341a471a051))).map Grid.toRows)
private def box27686_24_gram188_run0 : Option (Grid 12) := box27686_24_gram188_run0Rows.map Grid.ofRows
private theorem box27686_24_gram188_run0_eq : (box27686_24_gram187_left.bind (run row27686Orientation.signs 6 0xb398987387a3a341a471a051)) = box27686_24_gram188_run0 := by decide +kernel

private theorem box27686_24_gram188_run : box27686_24_gram187_left.bind (run row27686Orientation.signs 6 0xb398987387a3a341a471a051) = box27686_24_gram188_run0 :=
  box27686_24_gram188_run0_eq

private def box27686_24_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram188_run0 0 0 1 7 (-150582740089666) false).map Grid.toRows)
private def box27686_24_gram188_left : Option (Grid 12) := box27686_24_gram188_leftRows.map Grid.ofRows
private theorem box27686_24_gram188_left_eq : splitChild? row27686Orientation.signs box27686_24_gram188_run0 0 0 1 7 (-150582740089666) false = box27686_24_gram188_left := by decide +kernel

private def box27686_24_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram188_run0 0 0 1 7 (-150582740089666) true).map Grid.toRows)
private def box27686_24_gram188_right : Option (Grid 12) := box27686_24_gram188_rightRows.map Grid.ofRows
private theorem box27686_24_gram188_right_eq : splitChild? row27686Orientation.signs box27686_24_gram188_run0 0 0 1 7 (-150582740089666) true = box27686_24_gram188_right := by decide +kernel

private def box27686_24_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram188_left.bind (run row27686Orientation.signs 15 0xa983a370a94073a8a38787a38793a983a341a041a3709740a47143717031))).map Grid.toRows)
private def box27686_24_gram189_run0 : Option (Grid 12) := box27686_24_gram189_run0Rows.map Grid.ofRows
private theorem box27686_24_gram189_run0_eq : (box27686_24_gram188_left.bind (run row27686Orientation.signs 15 0xa983a370a94073a8a38787a38793a983a341a041a3709740a47143717031)) = box27686_24_gram189_run0 := by decide +kernel

private theorem box27686_24_gram189_run : box27686_24_gram188_left.bind (run row27686Orientation.signs 15 0xa983a370a94073a8a38787a38793a983a341a041a3709740a47143717031) = box27686_24_gram189_run0 :=
  box27686_24_gram189_run0_eq

def box27686_24_gram189 : Tree 12 := .close 15 0xa983a370a94073a8a38787a38793a983a341a041a3709740a47143717031
private theorem box27686_24_gram189_checked : box27686_24_gram189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram188_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram189_run (by decide +kernel)

private def box27686_24_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram188_right.bind (run row27686Orientation.signs 18 0x40a9a9b8ba81a940b198a9839873a0414031974087a3b19391738173a471a37143717031))).map Grid.toRows)
private def box27686_24_gram190_run0 : Option (Grid 12) := box27686_24_gram190_run0Rows.map Grid.ofRows
private theorem box27686_24_gram190_run0_eq : (box27686_24_gram188_right.bind (run row27686Orientation.signs 18 0x40a9a9b8ba81a940b198a9839873a0414031974087a3b19391738173a471a37143717031)) = box27686_24_gram190_run0 := by decide +kernel

private theorem box27686_24_gram190_run : box27686_24_gram188_right.bind (run row27686Orientation.signs 18 0x40a9a9b8ba81a940b198a9839873a0414031974087a3b19391738173a471a37143717031) = box27686_24_gram190_run0 :=
  box27686_24_gram190_run0_eq

def box27686_24_gram190 : Tree 12 := .close 18 0x40a9a9b8ba81a940b198a9839873a0414031974087a3b19391738173a471a37143717031
private theorem box27686_24_gram190_checked : box27686_24_gram190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram188_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram190_run (by decide +kernel)

def box27686_24_gram188 : Tree 12 := .split 6 0xb398987387a3a341a471a051 1 7 (-150582740089666) box27686_24_gram189 box27686_24_gram190
private theorem box27686_24_gram188_checked : box27686_24_gram188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram187_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram188_run box27686_24_gram188_left_eq box27686_24_gram188_right_eq box27686_24_gram189_checked box27686_24_gram190_checked

private def box27686_24_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram187_right.bind (run row27686Orientation.signs 32 0xb397b38797a3b783b753b3a9a9b8b7a89873b573ba81b19891a587a3b193b78398738173a351a940b39891a587a3987395735371a341a041a94087a3a98375a1a471a451a351a051))).map Grid.toRows)
private def box27686_24_gram191_run0 : Option (Grid 12) := box27686_24_gram191_run0Rows.map Grid.ofRows
private theorem box27686_24_gram191_run0_eq : (box27686_24_gram187_right.bind (run row27686Orientation.signs 32 0xb397b38797a3b783b753b3a9a9b8b7a89873b573ba81b19891a587a3b193b78398738173a351a940b39891a587a3987395735371a341a041a94087a3a98375a1a471a451a351a051)) = box27686_24_gram191_run0 := by decide +kernel

private def box27686_24_gram191_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram191_run0.bind (run row27686Orientation.signs 4 0xb397b38797a3b783))).map Grid.toRows)
private def box27686_24_gram191_run32 : Option (Grid 12) := box27686_24_gram191_run32Rows.map Grid.ofRows
private theorem box27686_24_gram191_run32_eq : (box27686_24_gram191_run0.bind (run row27686Orientation.signs 4 0xb397b38797a3b783)) = box27686_24_gram191_run32 := by decide +kernel

private theorem box27686_24_gram191_run : box27686_24_gram187_right.bind (run row27686Orientation.signs 36 0xb397b38797a3b783b753b3a9a9b8b7a89873b573ba81b19891a587a3b193b78398738173a351a940b39891a587a3987395735371a341a041a94087a3a98375a1a471a451a351a051) = box27686_24_gram191_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0xb397b38797a3b783b753b3a9a9b8b7a89873b573ba81b19891a587a3b193b78398738173a351a940b39891a587a3987395735371a341a041a94087a3a98375a1a471a451a351a051 box27686_24_gram191_run0_eq (box27686_24_gram191_run32_eq)

def box27686_24_gram191 : Tree 12 := .close 36 0xb397b38797a3b783b753b3a9a9b8b7a89873b573ba81b19891a587a3b193b78398738173a351a940b39891a587a3987395735371a341a041a94087a3a98375a1a471a451a351a051
private theorem box27686_24_gram191_checked : box27686_24_gram191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram187_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram191_run (by decide +kernel)

def box27686_24_gram187 : Tree 12 := .split 13 0x879398708793907380739870974087a391739073807350737031 1 10 (151587809946824) box27686_24_gram188 box27686_24_gram191
private theorem box27686_24_gram187_checked : box27686_24_gram187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram181_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram187_run box27686_24_gram187_left_eq box27686_24_gram187_right_eq box27686_24_gram188_checked box27686_24_gram191_checked

def box27686_24_gram181 : Tree 12 := .split 9 0x974087a3a34140319574a471437197417031 3 7 (-16201502563272) box27686_24_gram182 box27686_24_gram187
private theorem box27686_24_gram181_checked : box27686_24_gram181.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram180_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram181_run box27686_24_gram181_left_eq box27686_24_gram181_right_eq box27686_24_gram182_checked box27686_24_gram187_checked

private def box27686_24_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram180_right.bind (run row27686Orientation.signs 7 0x9740974140319143a47143717031))).map Grid.toRows)
private def box27686_24_gram192_run0 : Option (Grid 12) := box27686_24_gram192_run0Rows.map Grid.ofRows
private theorem box27686_24_gram192_run0_eq : (box27686_24_gram180_right.bind (run row27686Orientation.signs 7 0x9740974140319143a47143717031)) = box27686_24_gram192_run0 := by decide +kernel

private theorem box27686_24_gram192_run : box27686_24_gram180_right.bind (run row27686Orientation.signs 7 0x9740974140319143a47143717031) = box27686_24_gram192_run0 :=
  box27686_24_gram192_run0_eq

private def box27686_24_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram192_run0 0 0 3 7 (-16201502563272) false).map Grid.toRows)
private def box27686_24_gram192_left : Option (Grid 12) := box27686_24_gram192_leftRows.map Grid.ofRows
private theorem box27686_24_gram192_left_eq : splitChild? row27686Orientation.signs box27686_24_gram192_run0 0 0 3 7 (-16201502563272) false = box27686_24_gram192_left := by decide +kernel

private def box27686_24_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram192_run0 0 0 3 7 (-16201502563272) true).map Grid.toRows)
private def box27686_24_gram192_right : Option (Grid 12) := box27686_24_gram192_rightRows.map Grid.ofRows
private theorem box27686_24_gram192_right_eq : splitChild? row27686Orientation.signs box27686_24_gram192_run0 0 0 3 7 (-16201502563272) true = box27686_24_gram192_right := by decide +kernel

private def box27686_24_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram192_left.bind (run row27686Orientation.signs 18 0x847184a787a38793849380919871a34140319740914087a3907350739143a37143717031))).map Grid.toRows)
private def box27686_24_gram193_run0 : Option (Grid 12) := box27686_24_gram193_run0Rows.map Grid.ofRows
private theorem box27686_24_gram193_run0_eq : (box27686_24_gram192_left.bind (run row27686Orientation.signs 18 0x847184a787a38793849380919871a34140319740914087a3907350739143a37143717031)) = box27686_24_gram193_run0 := by decide +kernel

private theorem box27686_24_gram193_run : box27686_24_gram192_left.bind (run row27686Orientation.signs 18 0x847184a787a38793849380919871a34140319740914087a3907350739143a37143717031) = box27686_24_gram193_run0 :=
  box27686_24_gram193_run0_eq

private def box27686_24_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram193_run0 0 0 1 10 (151587809946824) false).map Grid.toRows)
private def box27686_24_gram193_left : Option (Grid 12) := box27686_24_gram193_leftRows.map Grid.ofRows
private theorem box27686_24_gram193_left_eq : splitChild? row27686Orientation.signs box27686_24_gram193_run0 0 0 1 10 (151587809946824) false = box27686_24_gram193_left := by decide +kernel

private def box27686_24_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram193_run0 0 0 1 10 (151587809946824) true).map Grid.toRows)
private def box27686_24_gram193_right : Option (Grid 12) := box27686_24_gram193_rightRows.map Grid.ofRows
private theorem box27686_24_gram193_right_eq : splitChild? row27686Orientation.signs box27686_24_gram193_run0 0 0 1 10 (151587809946824) true = box27686_24_gram193_right := by decide +kernel

private def box27686_24_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram193_left.bind (run row27686Orientation.signs 11 0x984080a384938471a041984087a380a3a471a051a341))).map Grid.toRows)
private def box27686_24_gram194_run0 : Option (Grid 12) := box27686_24_gram194_run0Rows.map Grid.ofRows
private theorem box27686_24_gram194_run0_eq : (box27686_24_gram193_left.bind (run row27686Orientation.signs 11 0x984080a384938471a041984087a380a3a471a051a341)) = box27686_24_gram194_run0 := by decide +kernel

private theorem box27686_24_gram194_run : box27686_24_gram193_left.bind (run row27686Orientation.signs 11 0x984080a384938471a041984087a380a3a471a051a341) = box27686_24_gram194_run0 :=
  box27686_24_gram194_run0_eq

private def box27686_24_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram194_run0 0 0 1 7 (-128525577849766) false).map Grid.toRows)
private def box27686_24_gram194_left : Option (Grid 12) := box27686_24_gram194_leftRows.map Grid.ofRows
private theorem box27686_24_gram194_left_eq : splitChild? row27686Orientation.signs box27686_24_gram194_run0 0 0 1 7 (-128525577849766) false = box27686_24_gram194_left := by decide +kernel

private def box27686_24_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram194_run0 0 0 1 7 (-128525577849766) true).map Grid.toRows)
private def box27686_24_gram194_right : Option (Grid 12) := box27686_24_gram194_rightRows.map Grid.ofRows
private theorem box27686_24_gram194_right_eq : splitChild? row27686Orientation.signs box27686_24_gram194_run0 0 0 1 7 (-128525577849766) true = box27686_24_gram194_right := by decide +kernel

private def box27686_24_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram194_left.bind (run row27686Orientation.signs 28 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b1988793b1939073b3989873527391733270974087a3a98375a1a471a3717031))).map Grid.toRows)
private def box27686_24_gram195_run0 : Option (Grid 12) := box27686_24_gram195_run0Rows.map Grid.ofRows
private theorem box27686_24_gram195_run0_eq : (box27686_24_gram194_left.bind (run row27686Orientation.signs 28 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b1988793b1939073b3989873527391733270974087a3a98375a1a471a3717031)) = box27686_24_gram195_run0 := by decide +kernel

private theorem box27686_24_gram195_run : box27686_24_gram194_left.bind (run row27686Orientation.signs 28 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b1988793b1939073b3989873527391733270974087a3a98375a1a471a3717031) = box27686_24_gram195_run0 :=
  box27686_24_gram195_run0_eq

def box27686_24_gram195 : Tree 12 := .close 28 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b1988793b1939073b3989873527391733270974087a3a98375a1a471a3717031
private theorem box27686_24_gram195_checked : box27686_24_gram195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram194_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram195_run (by decide +kernel)

private def box27686_24_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram194_right.bind (run row27686Orientation.signs 32 0xb7535372b562b73252b6b265b573b273b781b3a9a9b8b7a8ba81a940b1988793b19390839873917381738091a05150319740b39880a3879398735273917390735371a04140313270974087a3a98375a1a471a37143717031))).map Grid.toRows)
private def box27686_24_gram196_run0 : Option (Grid 12) := box27686_24_gram196_run0Rows.map Grid.ofRows
private theorem box27686_24_gram196_run0_eq : (box27686_24_gram194_right.bind (run row27686Orientation.signs 32 0xb7535372b562b73252b6b265b573b273b781b3a9a9b8b7a8ba81a940b1988793b19390839873917381738091a05150319740b39880a3879398735273917390735371a04140313270974087a3a98375a1a471a37143717031)) = box27686_24_gram196_run0 := by decide +kernel

private def box27686_24_gram196_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram196_run0.bind (run row27686Orientation.signs 12 0xb7535372b562b73252b6b265b573b273b781b3a9a9b8b7a8))).map Grid.toRows)
private def box27686_24_gram196_run32 : Option (Grid 12) := box27686_24_gram196_run32Rows.map Grid.ofRows
private theorem box27686_24_gram196_run32_eq : (box27686_24_gram196_run0.bind (run row27686Orientation.signs 12 0xb7535372b562b73252b6b265b573b273b781b3a9a9b8b7a8)) = box27686_24_gram196_run32 := by decide +kernel

private theorem box27686_24_gram196_run : box27686_24_gram194_right.bind (run row27686Orientation.signs 44 0xb7535372b562b73252b6b265b573b273b781b3a9a9b8b7a8ba81a940b1988793b19390839873917381738091a05150319740b39880a3879398735273917390735371a04140313270974087a3a98375a1a471a37143717031) = box27686_24_gram196_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0xb7535372b562b73252b6b265b573b273b781b3a9a9b8b7a8ba81a940b1988793b19390839873917381738091a05150319740b39880a3879398735273917390735371a04140313270974087a3a98375a1a471a37143717031 box27686_24_gram196_run0_eq (box27686_24_gram196_run32_eq)

def box27686_24_gram196 : Tree 12 := .close 44 0xb7535372b562b73252b6b265b573b273b781b3a9a9b8b7a8ba81a940b1988793b19390839873917381738091a05150319740b39880a3879398735273917390735371a04140313270974087a3a98375a1a471a37143717031
private theorem box27686_24_gram196_checked : box27686_24_gram196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram194_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram196_run (by decide +kernel)

def box27686_24_gram194 : Tree 12 := .split 11 0x984080a384938471a041984087a380a3a471a051a341 1 7 (-128525577849766) box27686_24_gram195 box27686_24_gram196
private theorem box27686_24_gram194_checked : box27686_24_gram194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram193_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram194_run box27686_24_gram194_left_eq box27686_24_gram194_right_eq box27686_24_gram195_checked box27686_24_gram196_checked

private def box27686_24_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram193_right.bind (run row27686Orientation.signs 12 0xb193b39887939873974087a3a341984080a3a471a051a041))).map Grid.toRows)
private def box27686_24_gram197_run0 : Option (Grid 12) := box27686_24_gram197_run0Rows.map Grid.ofRows
private theorem box27686_24_gram197_run0_eq : (box27686_24_gram193_right.bind (run row27686Orientation.signs 12 0xb193b39887939873974087a3a341984080a3a471a051a041)) = box27686_24_gram197_run0 := by decide +kernel

private theorem box27686_24_gram197_run : box27686_24_gram193_right.bind (run row27686Orientation.signs 12 0xb193b39887939873974087a3a341984080a3a471a051a041) = box27686_24_gram197_run0 :=
  box27686_24_gram197_run0_eq

private def box27686_24_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram197_run0 0 0 1 7 (-128525577849766) false).map Grid.toRows)
private def box27686_24_gram197_left : Option (Grid 12) := box27686_24_gram197_leftRows.map Grid.ofRows
private theorem box27686_24_gram197_left_eq : splitChild? row27686Orientation.signs box27686_24_gram197_run0 0 0 1 7 (-128525577849766) false = box27686_24_gram197_left := by decide +kernel

private def box27686_24_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram197_run0 0 0 1 7 (-128525577849766) true).map Grid.toRows)
private def box27686_24_gram197_right : Option (Grid 12) := box27686_24_gram197_rightRows.map Grid.ofRows
private theorem box27686_24_gram197_right_eq : splitChild? row27686Orientation.signs box27686_24_gram197_run0 0 0 1 7 (-128525577849766) true = box27686_24_gram197_right := by decide +kernel

private def box27686_24_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram197_left.bind (run row27686Orientation.signs 26 0xb793b753b3a9a9b8b7a8b375b573ba81b781a940b7a8b398b1988793b19398739173ba81a0419740a9838173907375a1a4717031))).map Grid.toRows)
private def box27686_24_gram198_run0 : Option (Grid 12) := box27686_24_gram198_run0Rows.map Grid.ofRows
private theorem box27686_24_gram198_run0_eq : (box27686_24_gram197_left.bind (run row27686Orientation.signs 26 0xb793b753b3a9a9b8b7a8b375b573ba81b781a940b7a8b398b1988793b19398739173ba81a0419740a9838173907375a1a4717031)) = box27686_24_gram198_run0 := by decide +kernel

private theorem box27686_24_gram198_run : box27686_24_gram197_left.bind (run row27686Orientation.signs 26 0xb793b753b3a9a9b8b7a8b375b573ba81b781a940b7a8b398b1988793b19398739173ba81a0419740a9838173907375a1a4717031) = box27686_24_gram198_run0 :=
  box27686_24_gram198_run0_eq

def box27686_24_gram198 : Tree 12 := .close 26 0xb793b753b3a9a9b8b7a8b375b573ba81b781a940b7a8b398b1988793b19398739173ba81a0419740a9838173907375a1a4717031
private theorem box27686_24_gram198_checked : box27686_24_gram198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram197_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram198_run (by decide +kernel)

private def box27686_24_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram197_right.bind (run row27686Orientation.signs 32 0x803181b991b8b1a5917497a3b5738173b7815371b3a9a9b8b7a8b19875a380a38793987391738173ba815371a0414031a9409740b19887a3b193a983908391738173a073807375a1a471a37143717031))).map Grid.toRows)
private def box27686_24_gram199_run0 : Option (Grid 12) := box27686_24_gram199_run0Rows.map Grid.ofRows
private theorem box27686_24_gram199_run0_eq : (box27686_24_gram197_right.bind (run row27686Orientation.signs 32 0x803181b991b8b1a5917497a3b5738173b7815371b3a9a9b8b7a8b19875a380a38793987391738173ba815371a0414031a9409740b19887a3b193a983908391738173a073807375a1a471a37143717031)) = box27686_24_gram199_run0 := by decide +kernel

private def box27686_24_gram199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram199_run0.bind (run row27686Orientation.signs 8 0x803181b991b8b1a5917497a3b5738173))).map Grid.toRows)
private def box27686_24_gram199_run32 : Option (Grid 12) := box27686_24_gram199_run32Rows.map Grid.ofRows
private theorem box27686_24_gram199_run32_eq : (box27686_24_gram199_run0.bind (run row27686Orientation.signs 8 0x803181b991b8b1a5917497a3b5738173)) = box27686_24_gram199_run32 := by decide +kernel

private theorem box27686_24_gram199_run : box27686_24_gram197_right.bind (run row27686Orientation.signs 40 0x803181b991b8b1a5917497a3b5738173b7815371b3a9a9b8b7a8b19875a380a38793987391738173ba815371a0414031a9409740b19887a3b193a983908391738173a073807375a1a471a37143717031) = box27686_24_gram199_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x803181b991b8b1a5917497a3b5738173b7815371b3a9a9b8b7a8b19875a380a38793987391738173ba815371a0414031a9409740b19887a3b193a983908391738173a073807375a1a471a37143717031 box27686_24_gram199_run0_eq (box27686_24_gram199_run32_eq)

def box27686_24_gram199 : Tree 12 := .close 40 0x803181b991b8b1a5917497a3b5738173b7815371b3a9a9b8b7a8b19875a380a38793987391738173ba815371a0414031a9409740b19887a3b193a983908391738173a073807375a1a471a37143717031
private theorem box27686_24_gram199_checked : box27686_24_gram199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram197_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram199_run (by decide +kernel)

def box27686_24_gram197 : Tree 12 := .split 12 0xb193b39887939873974087a3a341984080a3a471a051a041 1 7 (-128525577849766) box27686_24_gram198 box27686_24_gram199
private theorem box27686_24_gram197_checked : box27686_24_gram197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram193_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram197_run box27686_24_gram197_left_eq box27686_24_gram197_right_eq box27686_24_gram198_checked box27686_24_gram199_checked

def box27686_24_gram193 : Tree 12 := .split 18 0x847184a787a38793849380919871a34140319740914087a3907350739143a37143717031 1 10 (151587809946824) box27686_24_gram194 box27686_24_gram197
private theorem box27686_24_gram193_checked : box27686_24_gram193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram192_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram193_run box27686_24_gram193_left_eq box27686_24_gram193_right_eq box27686_24_gram194_checked box27686_24_gram197_checked

private def box27686_24_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram192_right.bind (run row27686Orientation.signs 4 0x9173974050737031))).map Grid.toRows)
private def box27686_24_gram200_run0 : Option (Grid 12) := box27686_24_gram200_run0Rows.map Grid.ofRows
private theorem box27686_24_gram200_run0_eq : (box27686_24_gram192_right.bind (run row27686Orientation.signs 4 0x9173974050737031)) = box27686_24_gram200_run0 := by decide +kernel

private theorem box27686_24_gram200_run : box27686_24_gram192_right.bind (run row27686Orientation.signs 4 0x9173974050737031) = box27686_24_gram200_run0 :=
  box27686_24_gram200_run0_eq

private def box27686_24_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram200_run0 0 0 1 10 (151587809946824) false).map Grid.toRows)
private def box27686_24_gram200_left : Option (Grid 12) := box27686_24_gram200_leftRows.map Grid.ofRows
private theorem box27686_24_gram200_left_eq : splitChild? row27686Orientation.signs box27686_24_gram200_run0 0 0 1 10 (151587809946824) false = box27686_24_gram200_left := by decide +kernel

private def box27686_24_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram200_run0 0 0 1 10 (151587809946824) true).map Grid.toRows)
private def box27686_24_gram200_right : Option (Grid 12) := box27686_24_gram200_rightRows.map Grid.ofRows
private theorem box27686_24_gram200_right_eq : splitChild? row27686Orientation.signs box27686_24_gram200_run0 0 0 1 10 (151587809946824) true = box27686_24_gram200_right := by decide +kernel

private def box27686_24_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram200_left.bind (run row27686Orientation.signs 13 0x8793984084a787938493981087a380a38073a341a041a471a051))).map Grid.toRows)
private def box27686_24_gram201_run0 : Option (Grid 12) := box27686_24_gram201_run0Rows.map Grid.ofRows
private theorem box27686_24_gram201_run0_eq : (box27686_24_gram200_left.bind (run row27686Orientation.signs 13 0x8793984084a787938493981087a380a38073a341a041a471a051)) = box27686_24_gram201_run0 := by decide +kernel

private theorem box27686_24_gram201_run : box27686_24_gram200_left.bind (run row27686Orientation.signs 13 0x8793984084a787938493981087a380a38073a341a041a471a051) = box27686_24_gram201_run0 :=
  box27686_24_gram201_run0_eq

private def box27686_24_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram201_run0 0 0 1 7 (-128525577849766) false).map Grid.toRows)
private def box27686_24_gram201_left : Option (Grid 12) := box27686_24_gram201_leftRows.map Grid.ofRows
private theorem box27686_24_gram201_left_eq : splitChild? row27686Orientation.signs box27686_24_gram201_run0 0 0 1 7 (-128525577849766) false = box27686_24_gram201_left := by decide +kernel

private def box27686_24_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram201_run0 0 0 1 7 (-128525577849766) true).map Grid.toRows)
private def box27686_24_gram201_right : Option (Grid 12) := box27686_24_gram201_rightRows.map Grid.ofRows
private theorem box27686_24_gram201_right_eq : splitChild? row27686Orientation.signs box27686_24_gram201_run0 0 0 1 7 (-128525577849766) true = box27686_24_gram201_right := by decide +kernel

private def box27686_24_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram201_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b398b1988793b19398739173817390739740b39887a38793a9839873527390735371a041327098409740807375a1a4718471a3717031))).map Grid.toRows)
private def box27686_24_gram202_run0 : Option (Grid 12) := box27686_24_gram202_run0Rows.map Grid.ofRows
private theorem box27686_24_gram202_run0_eq : (box27686_24_gram201_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b398b1988793b19398739173817390739740b39887a38793a9839873527390735371a041327098409740807375a1a4718471a3717031)) = box27686_24_gram202_run0 := by decide +kernel

private def box27686_24_gram202_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram202_run0.bind (run row27686Orientation.signs 7 0x52b6b265b573b273b753b3a9a9b8))).map Grid.toRows)
private def box27686_24_gram202_run32 : Option (Grid 12) := box27686_24_gram202_run32Rows.map Grid.ofRows
private theorem box27686_24_gram202_run32_eq : (box27686_24_gram202_run0.bind (run row27686Orientation.signs 7 0x52b6b265b573b273b753b3a9a9b8)) = box27686_24_gram202_run32 := by decide +kernel

private theorem box27686_24_gram202_run : box27686_24_gram201_left.bind (run row27686Orientation.signs 39 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b398b1988793b19398739173817390739740b39887a38793a9839873527390735371a041327098409740807375a1a4718471a3717031) = box27686_24_gram202_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b398b1988793b19398739173817390739740b39887a38793a9839873527390735371a041327098409740807375a1a4718471a3717031 box27686_24_gram202_run0_eq (box27686_24_gram202_run32_eq)

def box27686_24_gram202 : Tree 12 := .close 39 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b398b1988793b19398739173817390739740b39887a38793a9839873527390735371a041327098409740807375a1a4718471a3717031
private theorem box27686_24_gram202_checked : box27686_24_gram202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram201_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram202_run (by decide +kernel)

private def box27686_24_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram201_right.bind (run row27686Orientation.signs 18 0xb398879398739740914087a387939073a341403198409740849375a1a471847143717031))).map Grid.toRows)
private def box27686_24_gram203_run0 : Option (Grid 12) := box27686_24_gram203_run0Rows.map Grid.ofRows
private theorem box27686_24_gram203_run0_eq : (box27686_24_gram201_right.bind (run row27686Orientation.signs 18 0xb398879398739740914087a387939073a341403198409740849375a1a471847143717031)) = box27686_24_gram203_run0 := by decide +kernel

private theorem box27686_24_gram203_run : box27686_24_gram201_right.bind (run row27686Orientation.signs 18 0xb398879398739740914087a387939073a341403198409740849375a1a471847143717031) = box27686_24_gram203_run0 :=
  box27686_24_gram203_run0_eq

private def box27686_24_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram203_run0 0 0 3 7 (-10290783233313) false).map Grid.toRows)
private def box27686_24_gram203_left : Option (Grid 12) := box27686_24_gram203_leftRows.map Grid.ofRows
private theorem box27686_24_gram203_left_eq : splitChild? row27686Orientation.signs box27686_24_gram203_run0 0 0 3 7 (-10290783233313) false = box27686_24_gram203_left := by decide +kernel

private def box27686_24_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram203_run0 0 0 3 7 (-10290783233313) true).map Grid.toRows)
private def box27686_24_gram203_right : Option (Grid 12) := box27686_24_gram203_rightRows.map Grid.ofRows
private theorem box27686_24_gram203_right_eq : splitChild? row27686Orientation.signs box27686_24_gram203_run0 0 0 3 7 (-10290783233313) true = box27686_24_gram203_right := by decide +kernel

private def box27686_24_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram203_left.bind (run row27686Orientation.signs 27 0x52b6b265b573b273b781b3a9a9b8b7a88173ba813270a940b398b19887a38793b193a9839873527391738173a073a371537170313270))).map Grid.toRows)
private def box27686_24_gram204_run0 : Option (Grid 12) := box27686_24_gram204_run0Rows.map Grid.ofRows
private theorem box27686_24_gram204_run0_eq : (box27686_24_gram203_left.bind (run row27686Orientation.signs 27 0x52b6b265b573b273b781b3a9a9b8b7a88173ba813270a940b398b19887a38793b193a9839873527391738173a073a371537170313270)) = box27686_24_gram204_run0 := by decide +kernel

private theorem box27686_24_gram204_run : box27686_24_gram203_left.bind (run row27686Orientation.signs 27 0x52b6b265b573b273b781b3a9a9b8b7a88173ba813270a940b398b19887a38793b193a9839873527391738173a073a371537170313270) = box27686_24_gram204_run0 :=
  box27686_24_gram204_run0_eq

def box27686_24_gram204 : Tree 12 := .close 27 0x52b6b265b573b273b781b3a9a9b8b7a88173ba813270a940b398b19887a38793b193a9839873527391738173a073a371537170313270
private theorem box27686_24_gram204_checked : box27686_24_gram204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram203_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram204_run (by decide +kernel)

private def box27686_24_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram203_right.bind (run row27686Orientation.signs 24 0x52b6b265b573b273b3a9a9b8b7a8ba81b781a940b19887a38793b193a983987352739173817390739740a37170313270))).map Grid.toRows)
private def box27686_24_gram205_run0 : Option (Grid 12) := box27686_24_gram205_run0Rows.map Grid.ofRows
private theorem box27686_24_gram205_run0_eq : (box27686_24_gram203_right.bind (run row27686Orientation.signs 24 0x52b6b265b573b273b3a9a9b8b7a8ba81b781a940b19887a38793b193a983987352739173817390739740a37170313270)) = box27686_24_gram205_run0 := by decide +kernel

private theorem box27686_24_gram205_run : box27686_24_gram203_right.bind (run row27686Orientation.signs 24 0x52b6b265b573b273b3a9a9b8b7a8ba81b781a940b19887a38793b193a983987352739173817390739740a37170313270) = box27686_24_gram205_run0 :=
  box27686_24_gram205_run0_eq

def box27686_24_gram205 : Tree 12 := .close 24 0x52b6b265b573b273b3a9a9b8b7a8ba81b781a940b19887a38793b193a983987352739173817390739740a37170313270
private theorem box27686_24_gram205_checked : box27686_24_gram205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram203_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram205_run (by decide +kernel)

def box27686_24_gram203 : Tree 12 := .split 18 0xb398879398739740914087a387939073a341403198409740849375a1a471847143717031 3 7 (-10290783233313) box27686_24_gram204 box27686_24_gram205
private theorem box27686_24_gram203_checked : box27686_24_gram203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram201_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram203_run box27686_24_gram203_left_eq box27686_24_gram203_right_eq box27686_24_gram204_checked box27686_24_gram205_checked

def box27686_24_gram201 : Tree 12 := .split 13 0x8793984084a787938493981087a380a38073a341a041a471a051 1 7 (-128525577849766) box27686_24_gram202 box27686_24_gram203
private theorem box27686_24_gram201_checked : box27686_24_gram201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram200_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram201_run box27686_24_gram201_left_eq box27686_24_gram201_right_eq box27686_24_gram202_checked box27686_24_gram203_checked

private def box27686_24_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram200_right.bind (run row27686Orientation.signs 10 0x9840847184a787a387938493981080a3a341a041))).map Grid.toRows)
private def box27686_24_gram206_run0 : Option (Grid 12) := box27686_24_gram206_run0Rows.map Grid.ofRows
private theorem box27686_24_gram206_run0_eq : (box27686_24_gram200_right.bind (run row27686Orientation.signs 10 0x9840847184a787a387938493981080a3a341a041)) = box27686_24_gram206_run0 := by decide +kernel

private theorem box27686_24_gram206_run : box27686_24_gram200_right.bind (run row27686Orientation.signs 10 0x9840847184a787a387938493981080a3a341a041) = box27686_24_gram206_run0 :=
  box27686_24_gram206_run0_eq

private def box27686_24_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram206_run0 0 0 1 7 (-128525577849766) false).map Grid.toRows)
private def box27686_24_gram206_left : Option (Grid 12) := box27686_24_gram206_leftRows.map Grid.ofRows
private theorem box27686_24_gram206_left_eq : splitChild? row27686Orientation.signs box27686_24_gram206_run0 0 0 1 7 (-128525577849766) false = box27686_24_gram206_left := by decide +kernel

private def box27686_24_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram206_run0 0 0 1 7 (-128525577849766) true).map Grid.toRows)
private def box27686_24_gram206_right : Option (Grid 12) := box27686_24_gram206_rightRows.map Grid.ofRows
private theorem box27686_24_gram206_right_eq : splitChild? row27686Orientation.signs box27686_24_gram206_run0 0 0 1 7 (-128525577849766) true = box27686_24_gram206_right := by decide +kernel

private def box27686_24_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram206_left.bind (run row27686Orientation.signs 32 0xb75475b3b793b493b573b753b3a9a9b8b7a8b375ba81b781a940b7a8b1988793b193ba83987391738173a05150319740b3988793a983987390735371a3414031974087a375a154a1a471a37143717031))).map Grid.toRows)
private def box27686_24_gram207_run0 : Option (Grid 12) := box27686_24_gram207_run0Rows.map Grid.ofRows
private theorem box27686_24_gram207_run0_eq : (box27686_24_gram206_left.bind (run row27686Orientation.signs 32 0xb75475b3b793b493b573b753b3a9a9b8b7a8b375ba81b781a940b7a8b1988793b193ba83987391738173a05150319740b3988793a983987390735371a3414031974087a375a154a1a471a37143717031)) = box27686_24_gram207_run0 := by decide +kernel

private def box27686_24_gram207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram207_run0.bind (run row27686Orientation.signs 8 0xb75475b3b793b493b573b753b3a9a9b8))).map Grid.toRows)
private def box27686_24_gram207_run32 : Option (Grid 12) := box27686_24_gram207_run32Rows.map Grid.ofRows
private theorem box27686_24_gram207_run32_eq : (box27686_24_gram207_run0.bind (run row27686Orientation.signs 8 0xb75475b3b793b493b573b753b3a9a9b8)) = box27686_24_gram207_run32 := by decide +kernel

private theorem box27686_24_gram207_run : box27686_24_gram206_left.bind (run row27686Orientation.signs 40 0xb75475b3b793b493b573b753b3a9a9b8b7a8b375ba81b781a940b7a8b1988793b193ba83987391738173a05150319740b3988793a983987390735371a3414031974087a375a154a1a471a37143717031) = box27686_24_gram207_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xb75475b3b793b493b573b753b3a9a9b8b7a8b375ba81b781a940b7a8b1988793b193ba83987391738173a05150319740b3988793a983987390735371a3414031974087a375a154a1a471a37143717031 box27686_24_gram207_run0_eq (box27686_24_gram207_run32_eq)

def box27686_24_gram207 : Tree 12 := .close 40 0xb75475b3b793b493b573b753b3a9a9b8b7a8b375ba81b781a940b7a8b1988793b193ba83987391738173a05150319740b3988793a983987390735371a3414031974087a375a154a1a471a37143717031
private theorem box27686_24_gram207_checked : box27686_24_gram207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram206_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram207_run (by decide +kernel)

private def box27686_24_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram206_right.bind (run row27686Orientation.signs 32 0xa152a25152b6b265b573b273b781b3a9a9b8b7a8ba81a940b1988793b19398735273917381739073a05150319740b39887a38793a98397839873a27321735371a34140313270974087a3907375a1a471a37143717031))).map Grid.toRows)
private def box27686_24_gram208_run0 : Option (Grid 12) := box27686_24_gram208_run0Rows.map Grid.ofRows
private theorem box27686_24_gram208_run0_eq : (box27686_24_gram206_right.bind (run row27686Orientation.signs 32 0xa152a25152b6b265b573b273b781b3a9a9b8b7a8ba81a940b1988793b19398735273917381739073a05150319740b39887a38793a98397839873a27321735371a34140313270974087a3907375a1a471a37143717031)) = box27686_24_gram208_run0 := by decide +kernel

private def box27686_24_gram208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram208_run0.bind (run row27686Orientation.signs 11 0xa152a25152b6b265b573b273b781b3a9a9b8b7a8ba81))).map Grid.toRows)
private def box27686_24_gram208_run32 : Option (Grid 12) := box27686_24_gram208_run32Rows.map Grid.ofRows
private theorem box27686_24_gram208_run32_eq : (box27686_24_gram208_run0.bind (run row27686Orientation.signs 11 0xa152a25152b6b265b573b273b781b3a9a9b8b7a8ba81)) = box27686_24_gram208_run32 := by decide +kernel

private theorem box27686_24_gram208_run : box27686_24_gram206_right.bind (run row27686Orientation.signs 43 0xa152a25152b6b265b573b273b781b3a9a9b8b7a8ba81a940b1988793b19398735273917381739073a05150319740b39887a38793a98397839873a27321735371a34140313270974087a3907375a1a471a37143717031) = box27686_24_gram208_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xa152a25152b6b265b573b273b781b3a9a9b8b7a8ba81a940b1988793b19398735273917381739073a05150319740b39887a38793a98397839873a27321735371a34140313270974087a3907375a1a471a37143717031 box27686_24_gram208_run0_eq (box27686_24_gram208_run32_eq)

def box27686_24_gram208 : Tree 12 := .close 43 0xa152a25152b6b265b573b273b781b3a9a9b8b7a8ba81a940b1988793b19398735273917381739073a05150319740b39887a38793a98397839873a27321735371a34140313270974087a3907375a1a471a37143717031
private theorem box27686_24_gram208_checked : box27686_24_gram208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram206_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram208_run (by decide +kernel)

def box27686_24_gram206 : Tree 12 := .split 10 0x9840847184a787a387938493981080a3a341a041 1 7 (-128525577849766) box27686_24_gram207 box27686_24_gram208
private theorem box27686_24_gram206_checked : box27686_24_gram206.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram200_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram206_run box27686_24_gram206_left_eq box27686_24_gram206_right_eq box27686_24_gram207_checked box27686_24_gram208_checked

def box27686_24_gram200 : Tree 12 := .split 4 0x9173974050737031 1 10 (151587809946824) box27686_24_gram201 box27686_24_gram206
private theorem box27686_24_gram200_checked : box27686_24_gram200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram192_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram200_run box27686_24_gram200_left_eq box27686_24_gram200_right_eq box27686_24_gram201_checked box27686_24_gram206_checked

def box27686_24_gram192 : Tree 12 := .split 7 0x9740974140319143a47143717031 3 7 (-16201502563272) box27686_24_gram193 box27686_24_gram200
private theorem box27686_24_gram192_checked : box27686_24_gram192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram180_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram192_run box27686_24_gram192_left_eq box27686_24_gram192_right_eq box27686_24_gram193_checked box27686_24_gram200_checked

def box27686_24_gram180 : Tree 12 := .split 3 0x437575a154a1 1 7 (-139554158969716) box27686_24_gram181 box27686_24_gram192
theorem box27686_24_gram180_checked : box27686_24_gram180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram160_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram180_run box27686_24_gram180_left_eq box27686_24_gram180_right_eq box27686_24_gram181_checked box27686_24_gram192_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
