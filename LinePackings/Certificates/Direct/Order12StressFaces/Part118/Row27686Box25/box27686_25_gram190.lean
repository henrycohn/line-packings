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
private def box27686_25_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram168_right.bind (run row27686Orientation.signs 3 0x437575a154a1))).map Grid.toRows)
private def box27686_25_gram190_run0 : Option (Grid 12) := box27686_25_gram190_run0Rows.map Grid.ofRows
private theorem box27686_25_gram190_run0_eq : (box27686_25_gram168_right.bind (run row27686Orientation.signs 3 0x437575a154a1)) = box27686_25_gram190_run0 := by decide +kernel

private theorem box27686_25_gram190_run : box27686_25_gram168_right.bind (run row27686Orientation.signs 3 0x437575a154a1) = box27686_25_gram190_run0 :=
  box27686_25_gram190_run0_eq

private def box27686_25_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram190_run0 0 0 1 7 (-139550024769679) false).map Grid.toRows)
private def box27686_25_gram190_left : Option (Grid 12) := box27686_25_gram190_leftRows.map Grid.ofRows
private theorem box27686_25_gram190_left_eq : splitChild? row27686Orientation.signs box27686_25_gram190_run0 0 0 1 7 (-139550024769679) false = box27686_25_gram190_left := by decide +kernel

private def box27686_25_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram190_run0 0 0 1 7 (-139550024769679) true).map Grid.toRows)
private def box27686_25_gram190_right : Option (Grid 12) := box27686_25_gram190_rightRows.map Grid.ofRows
private theorem box27686_25_gram190_right_eq : splitChild? row27686Orientation.signs box27686_25_gram190_run0 0 0 1 7 (-139550024769679) true = box27686_25_gram190_right := by decide +kernel

private def box27686_25_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram190_left.bind (run row27686Orientation.signs 9 0x974087a3a34140319574a471437197417031))).map Grid.toRows)
private def box27686_25_gram191_run0 : Option (Grid 12) := box27686_25_gram191_run0Rows.map Grid.ofRows
private theorem box27686_25_gram191_run0_eq : (box27686_25_gram190_left.bind (run row27686Orientation.signs 9 0x974087a3a34140319574a471437197417031)) = box27686_25_gram191_run0 := by decide +kernel

private theorem box27686_25_gram191_run : box27686_25_gram190_left.bind (run row27686Orientation.signs 9 0x974087a3a34140319574a471437197417031) = box27686_25_gram191_run0 :=
  box27686_25_gram191_run0_eq

private def box27686_25_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram191_run0 0 0 3 7 (-15735491598025) false).map Grid.toRows)
private def box27686_25_gram191_left : Option (Grid 12) := box27686_25_gram191_leftRows.map Grid.ofRows
private theorem box27686_25_gram191_left_eq : splitChild? row27686Orientation.signs box27686_25_gram191_run0 0 0 3 7 (-15735491598025) false = box27686_25_gram191_left := by decide +kernel

private def box27686_25_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram191_run0 0 0 3 7 (-15735491598025) true).map Grid.toRows)
private def box27686_25_gram191_right : Option (Grid 12) := box27686_25_gram191_rightRows.map Grid.ofRows
private theorem box27686_25_gram191_right_eq : splitChild? row27686Orientation.signs box27686_25_gram191_run0 0 0 3 7 (-15735491598025) true = box27686_25_gram191_right := by decide +kernel

private def box27686_25_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram191_left.bind (run row27686Orientation.signs 17 0x8793917380739870974080a38793a04140319870974087a390738073507343717031))).map Grid.toRows)
private def box27686_25_gram192_run0 : Option (Grid 12) := box27686_25_gram192_run0Rows.map Grid.ofRows
private theorem box27686_25_gram192_run0_eq : (box27686_25_gram191_left.bind (run row27686Orientation.signs 17 0x8793917380739870974080a38793a04140319870974087a390738073507343717031)) = box27686_25_gram192_run0 := by decide +kernel

private theorem box27686_25_gram192_run : box27686_25_gram191_left.bind (run row27686Orientation.signs 17 0x8793917380739870974080a38793a04140319870974087a390738073507343717031) = box27686_25_gram192_run0 :=
  box27686_25_gram192_run0_eq

private def box27686_25_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram192_run0 0 0 1 10 (151885685685651) false).map Grid.toRows)
private def box27686_25_gram192_left : Option (Grid 12) := box27686_25_gram192_leftRows.map Grid.ofRows
private theorem box27686_25_gram192_left_eq : splitChild? row27686Orientation.signs box27686_25_gram192_run0 0 0 1 10 (151885685685651) false = box27686_25_gram192_left := by decide +kernel

private def box27686_25_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram192_run0 0 0 1 10 (151885685685651) true).map Grid.toRows)
private def box27686_25_gram192_right : Option (Grid 12) := box27686_25_gram192_rightRows.map Grid.ofRows
private theorem box27686_25_gram192_right_eq : splitChild? row27686Orientation.signs box27686_25_gram192_run0 0 0 1 10 (151885685685651) true = box27686_25_gram192_right := by decide +kernel

private def box27686_25_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram192_left.bind (run row27686Orientation.signs 10 0xb398987387a3a341a041987087a3a471a051a341))).map Grid.toRows)
private def box27686_25_gram193_run0 : Option (Grid 12) := box27686_25_gram193_run0Rows.map Grid.ofRows
private theorem box27686_25_gram193_run0_eq : (box27686_25_gram192_left.bind (run row27686Orientation.signs 10 0xb398987387a3a341a041987087a3a471a051a341)) = box27686_25_gram193_run0 := by decide +kernel

private theorem box27686_25_gram193_run : box27686_25_gram192_left.bind (run row27686Orientation.signs 10 0xb398987387a3a341a041987087a3a471a051a341) = box27686_25_gram193_run0 :=
  box27686_25_gram193_run0_eq

private def box27686_25_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram193_run0 0 0 1 7 (-150393653584589) false).map Grid.toRows)
private def box27686_25_gram193_left : Option (Grid 12) := box27686_25_gram193_leftRows.map Grid.ofRows
private theorem box27686_25_gram193_left_eq : splitChild? row27686Orientation.signs box27686_25_gram193_run0 0 0 1 7 (-150393653584589) false = box27686_25_gram193_left := by decide +kernel

private def box27686_25_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram193_run0 0 0 1 7 (-150393653584589) true).map Grid.toRows)
private def box27686_25_gram193_right : Option (Grid 12) := box27686_25_gram193_rightRows.map Grid.ofRows
private theorem box27686_25_gram193_right_eq : splitChild? row27686Orientation.signs box27686_25_gram193_run0 0 0 1 7 (-150393653584589) true = box27686_25_gram193_right := by decide +kernel

private def box27686_25_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram193_left.bind (run row27686Orientation.signs 15 0xa9b8ba81a940b198b193987391738173a04140319740a983a47143717031))).map Grid.toRows)
private def box27686_25_gram194_run0 : Option (Grid 12) := box27686_25_gram194_run0Rows.map Grid.ofRows
private theorem box27686_25_gram194_run0_eq : (box27686_25_gram193_left.bind (run row27686Orientation.signs 15 0xa9b8ba81a940b198b193987391738173a04140319740a983a47143717031)) = box27686_25_gram194_run0 := by decide +kernel

private theorem box27686_25_gram194_run : box27686_25_gram193_left.bind (run row27686Orientation.signs 15 0xa9b8ba81a940b198b193987391738173a04140319740a983a47143717031) = box27686_25_gram194_run0 :=
  box27686_25_gram194_run0_eq

def box27686_25_gram194 : Tree 12 := .close 15 0xa9b8ba81a940b198b193987391738173a04140319740a983a47143717031
private theorem box27686_25_gram194_checked : box27686_25_gram194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram193_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram194_run (by decide +kernel)

private def box27686_25_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram193_right.bind (run row27686Orientation.signs 20 0x70437041431040a9a9b89873ba81a041a9409740b19887a3b193a983917381739073a471a3717031))).map Grid.toRows)
private def box27686_25_gram195_run0 : Option (Grid 12) := box27686_25_gram195_run0Rows.map Grid.ofRows
private theorem box27686_25_gram195_run0_eq : (box27686_25_gram193_right.bind (run row27686Orientation.signs 20 0x70437041431040a9a9b89873ba81a041a9409740b19887a3b193a983917381739073a471a3717031)) = box27686_25_gram195_run0 := by decide +kernel

private theorem box27686_25_gram195_run : box27686_25_gram193_right.bind (run row27686Orientation.signs 20 0x70437041431040a9a9b89873ba81a041a9409740b19887a3b193a983917381739073a471a3717031) = box27686_25_gram195_run0 :=
  box27686_25_gram195_run0_eq

def box27686_25_gram195 : Tree 12 := .close 20 0x70437041431040a9a9b89873ba81a041a9409740b19887a3b193a983917381739073a471a3717031
private theorem box27686_25_gram195_checked : box27686_25_gram195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram193_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram195_run (by decide +kernel)

def box27686_25_gram193 : Tree 12 := .split 10 0xb398987387a3a341a041987087a3a471a051a341 1 7 (-150393653584589) box27686_25_gram194 box27686_25_gram195
private theorem box27686_25_gram193_checked : box27686_25_gram193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram192_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram193_run box27686_25_gram193_left_eq box27686_25_gram193_right_eq box27686_25_gram194_checked box27686_25_gram195_checked

private def box27686_25_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram192_right.bind (run row27686Orientation.signs 32 0xb197b1a57194917497a3b783b5739173b753a34197a0a490b3a9a9b8b7a8b573ba81b781b198b19398738173a940b7a8b39887a3a9839873a341a041987087a375a1a471a051a341))).map Grid.toRows)
private def box27686_25_gram196_run0 : Option (Grid 12) := box27686_25_gram196_run0Rows.map Grid.ofRows
private theorem box27686_25_gram196_run0_eq : (box27686_25_gram192_right.bind (run row27686Orientation.signs 32 0xb197b1a57194917497a3b783b5739173b753a34197a0a490b3a9a9b8b7a8b573ba81b781b198b19398738173a940b7a8b39887a3a9839873a341a041987087a375a1a471a051a341)) = box27686_25_gram196_run0 := by decide +kernel

private def box27686_25_gram196_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram196_run0.bind (run row27686Orientation.signs 4 0xb197b1a571949174))).map Grid.toRows)
private def box27686_25_gram196_run32 : Option (Grid 12) := box27686_25_gram196_run32Rows.map Grid.ofRows
private theorem box27686_25_gram196_run32_eq : (box27686_25_gram196_run0.bind (run row27686Orientation.signs 4 0xb197b1a571949174)) = box27686_25_gram196_run32 := by decide +kernel

private theorem box27686_25_gram196_run : box27686_25_gram192_right.bind (run row27686Orientation.signs 36 0xb197b1a57194917497a3b783b5739173b753a34197a0a490b3a9a9b8b7a8b573ba81b781b198b19398738173a940b7a8b39887a3a9839873a341a041987087a375a1a471a051a341) = box27686_25_gram196_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0xb197b1a57194917497a3b783b5739173b753a34197a0a490b3a9a9b8b7a8b573ba81b781b198b19398738173a940b7a8b39887a3a9839873a341a041987087a375a1a471a051a341 box27686_25_gram196_run0_eq (box27686_25_gram196_run32_eq)

def box27686_25_gram196 : Tree 12 := .close 36 0xb197b1a57194917497a3b783b5739173b753a34197a0a490b3a9a9b8b7a8b573ba81b781b198b19398738173a940b7a8b39887a3a9839873a341a041987087a375a1a471a051a341
private theorem box27686_25_gram196_checked : box27686_25_gram196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram192_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram196_run (by decide +kernel)

def box27686_25_gram192 : Tree 12 := .split 17 0x8793917380739870974080a38793a04140319870974087a390738073507343717031 1 10 (151885685685651) box27686_25_gram193 box27686_25_gram196
private theorem box27686_25_gram192_checked : box27686_25_gram192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram191_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram192_run box27686_25_gram192_left_eq box27686_25_gram192_right_eq box27686_25_gram193_checked box27686_25_gram196_checked

private def box27686_25_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram191_right.bind (run row27686Orientation.signs 12 0x879398708793917380739870974087a39073807350737031))).map Grid.toRows)
private def box27686_25_gram197_run0 : Option (Grid 12) := box27686_25_gram197_run0Rows.map Grid.ofRows
private theorem box27686_25_gram197_run0_eq : (box27686_25_gram191_right.bind (run row27686Orientation.signs 12 0x879398708793917380739870974087a39073807350737031)) = box27686_25_gram197_run0 := by decide +kernel

private theorem box27686_25_gram197_run : box27686_25_gram191_right.bind (run row27686Orientation.signs 12 0x879398708793917380739870974087a39073807350737031) = box27686_25_gram197_run0 :=
  box27686_25_gram197_run0_eq

private def box27686_25_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram197_run0 0 0 1 10 (151885685685651) false).map Grid.toRows)
private def box27686_25_gram197_left : Option (Grid 12) := box27686_25_gram197_leftRows.map Grid.ofRows
private theorem box27686_25_gram197_left_eq : splitChild? row27686Orientation.signs box27686_25_gram197_run0 0 0 1 10 (151885685685651) false = box27686_25_gram197_left := by decide +kernel

private def box27686_25_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram197_run0 0 0 1 10 (151885685685651) true).map Grid.toRows)
private def box27686_25_gram197_right : Option (Grid 12) := box27686_25_gram197_rightRows.map Grid.ofRows
private theorem box27686_25_gram197_right_eq : splitChild? row27686Orientation.signs box27686_25_gram197_run0 0 0 1 10 (151885685685651) true = box27686_25_gram197_right := by decide +kernel

private def box27686_25_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram197_left.bind (run row27686Orientation.signs 5 0xb398987387a3a051a341))).map Grid.toRows)
private def box27686_25_gram198_run0 : Option (Grid 12) := box27686_25_gram198_run0Rows.map Grid.ofRows
private theorem box27686_25_gram198_run0_eq : (box27686_25_gram197_left.bind (run row27686Orientation.signs 5 0xb398987387a3a051a341)) = box27686_25_gram198_run0 := by decide +kernel

private theorem box27686_25_gram198_run : box27686_25_gram197_left.bind (run row27686Orientation.signs 5 0xb398987387a3a051a341) = box27686_25_gram198_run0 :=
  box27686_25_gram198_run0_eq

private def box27686_25_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram198_run0 0 0 1 7 (-150393653584589) false).map Grid.toRows)
private def box27686_25_gram198_left : Option (Grid 12) := box27686_25_gram198_leftRows.map Grid.ofRows
private theorem box27686_25_gram198_left_eq : splitChild? row27686Orientation.signs box27686_25_gram198_run0 0 0 1 7 (-150393653584589) false = box27686_25_gram198_left := by decide +kernel

private def box27686_25_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram198_run0 0 0 1 7 (-150393653584589) true).map Grid.toRows)
private def box27686_25_gram198_right : Option (Grid 12) := box27686_25_gram198_rightRows.map Grid.ofRows
private theorem box27686_25_gram198_right_eq : splitChild? row27686Orientation.signs box27686_25_gram198_run0 0 0 1 7 (-150393653584589) true = box27686_25_gram198_right := by decide +kernel

private def box27686_25_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram198_left.bind (run row27686Orientation.signs 11 0x73a88793a370974073a887934031a370974043717031))).map Grid.toRows)
private def box27686_25_gram199_run0 : Option (Grid 12) := box27686_25_gram199_run0Rows.map Grid.ofRows
private theorem box27686_25_gram199_run0_eq : (box27686_25_gram198_left.bind (run row27686Orientation.signs 11 0x73a88793a370974073a887934031a370974043717031)) = box27686_25_gram199_run0 := by decide +kernel

private theorem box27686_25_gram199_run : box27686_25_gram198_left.bind (run row27686Orientation.signs 11 0x73a88793a370974073a887934031a370974043717031) = box27686_25_gram199_run0 :=
  box27686_25_gram199_run0_eq

def box27686_25_gram199 : Tree 12 := .close 11 0x73a88793a370974073a887934031a370974043717031
private theorem box27686_25_gram199_checked : box27686_25_gram199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram198_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram199_run (by decide +kernel)

private def box27686_25_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram198_right.bind (run row27686Orientation.signs 19 0x40a9a9b8ba81a940b198a983987391738173a0414031974087a3b1939173a471a37143717031))).map Grid.toRows)
private def box27686_25_gram200_run0 : Option (Grid 12) := box27686_25_gram200_run0Rows.map Grid.ofRows
private theorem box27686_25_gram200_run0_eq : (box27686_25_gram198_right.bind (run row27686Orientation.signs 19 0x40a9a9b8ba81a940b198a983987391738173a0414031974087a3b1939173a471a37143717031)) = box27686_25_gram200_run0 := by decide +kernel

private theorem box27686_25_gram200_run : box27686_25_gram198_right.bind (run row27686Orientation.signs 19 0x40a9a9b8ba81a940b198a983987391738173a0414031974087a3b1939173a471a37143717031) = box27686_25_gram200_run0 :=
  box27686_25_gram200_run0_eq

def box27686_25_gram200 : Tree 12 := .close 19 0x40a9a9b8ba81a940b198a983987391738173a0414031974087a3b1939173a471a37143717031
private theorem box27686_25_gram200_checked : box27686_25_gram200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram198_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram200_run (by decide +kernel)

def box27686_25_gram198 : Tree 12 := .split 5 0xb398987387a3a051a341 1 7 (-150393653584589) box27686_25_gram199 box27686_25_gram200
private theorem box27686_25_gram198_checked : box27686_25_gram198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram197_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram198_run box27686_25_gram198_left_eq box27686_25_gram198_right_eq box27686_25_gram199_checked box27686_25_gram200_checked

private def box27686_25_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram197_right.bind (run row27686Orientation.signs 32 0x803181b9b1a5917497a38193b5739173b781a34197a0a490b3a9a9b8b7a88073ba81b198b19381939873a351b39891a587a3987395735371a341a94087a3a98375a1a471a051a341a041))).map Grid.toRows)
private def box27686_25_gram201_run0 : Option (Grid 12) := box27686_25_gram201_run0Rows.map Grid.ofRows
private theorem box27686_25_gram201_run0_eq : (box27686_25_gram197_right.bind (run row27686Orientation.signs 32 0x803181b9b1a5917497a38193b5739173b781a34197a0a490b3a9a9b8b7a88073ba81b198b19381939873a351b39891a587a3987395735371a341a94087a3a98375a1a471a051a341a041)) = box27686_25_gram201_run0 := by decide +kernel

private def box27686_25_gram201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram201_run0.bind (run row27686Orientation.signs 5 0x803181b9b1a5917497a3))).map Grid.toRows)
private def box27686_25_gram201_run32 : Option (Grid 12) := box27686_25_gram201_run32Rows.map Grid.ofRows
private theorem box27686_25_gram201_run32_eq : (box27686_25_gram201_run0.bind (run row27686Orientation.signs 5 0x803181b9b1a5917497a3)) = box27686_25_gram201_run32 := by decide +kernel

private theorem box27686_25_gram201_run : box27686_25_gram197_right.bind (run row27686Orientation.signs 37 0x803181b9b1a5917497a38193b5739173b781a34197a0a490b3a9a9b8b7a88073ba81b198b19381939873a351b39891a587a3987395735371a341a94087a3a98375a1a471a051a341a041) = box27686_25_gram201_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x803181b9b1a5917497a38193b5739173b781a34197a0a490b3a9a9b8b7a88073ba81b198b19381939873a351b39891a587a3987395735371a341a94087a3a98375a1a471a051a341a041 box27686_25_gram201_run0_eq (box27686_25_gram201_run32_eq)

def box27686_25_gram201 : Tree 12 := .close 37 0x803181b9b1a5917497a38193b5739173b781a34197a0a490b3a9a9b8b7a88073ba81b198b19381939873a351b39891a587a3987395735371a341a94087a3a98375a1a471a051a341a041
private theorem box27686_25_gram201_checked : box27686_25_gram201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram197_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram201_run (by decide +kernel)

def box27686_25_gram197 : Tree 12 := .split 12 0x879398708793917380739870974087a39073807350737031 1 10 (151885685685651) box27686_25_gram198 box27686_25_gram201
private theorem box27686_25_gram197_checked : box27686_25_gram197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram191_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram197_run box27686_25_gram197_left_eq box27686_25_gram197_right_eq box27686_25_gram198_checked box27686_25_gram201_checked

def box27686_25_gram191 : Tree 12 := .split 9 0x974087a3a34140319574a471437197417031 3 7 (-15735491598025) box27686_25_gram192 box27686_25_gram197
private theorem box27686_25_gram191_checked : box27686_25_gram191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram190_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram191_run box27686_25_gram191_left_eq box27686_25_gram191_right_eq box27686_25_gram192_checked box27686_25_gram197_checked

private def box27686_25_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram190_right.bind (run row27686Orientation.signs 8 0x97409741a34140319143a47143717031))).map Grid.toRows)
private def box27686_25_gram202_run0 : Option (Grid 12) := box27686_25_gram202_run0Rows.map Grid.ofRows
private theorem box27686_25_gram202_run0_eq : (box27686_25_gram190_right.bind (run row27686Orientation.signs 8 0x97409741a34140319143a47143717031)) = box27686_25_gram202_run0 := by decide +kernel

private theorem box27686_25_gram202_run : box27686_25_gram190_right.bind (run row27686Orientation.signs 8 0x97409741a34140319143a47143717031) = box27686_25_gram202_run0 :=
  box27686_25_gram202_run0_eq

private def box27686_25_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram202_run0 0 0 3 7 (-15735491598025) false).map Grid.toRows)
private def box27686_25_gram202_left : Option (Grid 12) := box27686_25_gram202_leftRows.map Grid.ofRows
private theorem box27686_25_gram202_left_eq : splitChild? row27686Orientation.signs box27686_25_gram202_run0 0 0 3 7 (-15735491598025) false = box27686_25_gram202_left := by decide +kernel

private def box27686_25_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram202_run0 0 0 3 7 (-15735491598025) true).map Grid.toRows)
private def box27686_25_gram202_right : Option (Grid 12) := box27686_25_gram202_rightRows.map Grid.ofRows
private theorem box27686_25_gram202_right_eq : splitChild? row27686Orientation.signs box27686_25_gram202_run0 0 0 3 7 (-15735491598025) true = box27686_25_gram202_right := by decide +kernel

private def box27686_25_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram202_left.bind (run row27686Orientation.signs 11 0x847184a7879398719740914087a39173a37143717031))).map Grid.toRows)
private def box27686_25_gram203_run0 : Option (Grid 12) := box27686_25_gram203_run0Rows.map Grid.ofRows
private theorem box27686_25_gram203_run0_eq : (box27686_25_gram202_left.bind (run row27686Orientation.signs 11 0x847184a7879398719740914087a39173a37143717031)) = box27686_25_gram203_run0 := by decide +kernel

private theorem box27686_25_gram203_run : box27686_25_gram202_left.bind (run row27686Orientation.signs 11 0x847184a7879398719740914087a39173a37143717031) = box27686_25_gram203_run0 :=
  box27686_25_gram203_run0_eq

private def box27686_25_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram203_run0 0 0 1 10 (151885685685651) false).map Grid.toRows)
private def box27686_25_gram203_left : Option (Grid 12) := box27686_25_gram203_leftRows.map Grid.ofRows
private theorem box27686_25_gram203_left_eq : splitChild? row27686Orientation.signs box27686_25_gram203_run0 0 0 1 10 (151885685685651) false = box27686_25_gram203_left := by decide +kernel

private def box27686_25_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram203_run0 0 0 1 10 (151885685685651) true).map Grid.toRows)
private def box27686_25_gram203_right : Option (Grid 12) := box27686_25_gram203_rightRows.map Grid.ofRows
private theorem box27686_25_gram203_right_eq : splitChild? row27686Orientation.signs box27686_25_gram203_run0 0 0 1 10 (151885685685651) true = box27686_25_gram203_right := by decide +kernel

private def box27686_25_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram203_left.bind (run row27686Orientation.signs 13 0x984080a3879384938471a041984087a384938073a471a051a341))).map Grid.toRows)
private def box27686_25_gram204_run0 : Option (Grid 12) := box27686_25_gram204_run0Rows.map Grid.ofRows
private theorem box27686_25_gram204_run0_eq : (box27686_25_gram203_left.bind (run row27686Orientation.signs 13 0x984080a3879384938471a041984087a384938073a471a051a341)) = box27686_25_gram204_run0 := by decide +kernel

private theorem box27686_25_gram204_run : box27686_25_gram203_left.bind (run row27686Orientation.signs 13 0x984080a3879384938471a041984087a384938073a471a051a341) = box27686_25_gram204_run0 :=
  box27686_25_gram204_run0_eq

private def box27686_25_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram204_run0 0 0 1 7 (-128706395954769) false).map Grid.toRows)
private def box27686_25_gram204_left : Option (Grid 12) := box27686_25_gram204_leftRows.map Grid.ofRows
private theorem box27686_25_gram204_left_eq : splitChild? row27686Orientation.signs box27686_25_gram204_run0 0 0 1 7 (-128706395954769) false = box27686_25_gram204_left := by decide +kernel

private def box27686_25_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram204_run0 0 0 1 7 (-128706395954769) true).map Grid.toRows)
private def box27686_25_gram204_right : Option (Grid 12) := box27686_25_gram204_rightRows.map Grid.ofRows
private theorem box27686_25_gram204_right_eq : splitChild? row27686Orientation.signs box27686_25_gram204_run0 0 0 1 7 (-128706395954769) true = box27686_25_gram204_right := by decide +kernel

private def box27686_25_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram204_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b1988793b193b7a8b3989873527391735371a04140313270974087a3a983907375a1a471a37143717031))).map Grid.toRows)
private def box27686_25_gram205_run0 : Option (Grid 12) := box27686_25_gram205_run0Rows.map Grid.ofRows
private theorem box27686_25_gram205_run0_eq : (box27686_25_gram204_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b1988793b193b7a8b3989873527391735371a04140313270974087a3a983907375a1a471a37143717031)) = box27686_25_gram205_run0 := by decide +kernel

private def box27686_25_gram205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram205_run0.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_25_gram205_run32 : Option (Grid 12) := box27686_25_gram205_run32Rows.map Grid.ofRows
private theorem box27686_25_gram205_run32_eq : (box27686_25_gram205_run0.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_25_gram205_run32 := by decide +kernel

private theorem box27686_25_gram205_run : box27686_25_gram204_left.bind (run row27686Orientation.signs 33 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b1988793b193b7a8b3989873527391735371a04140313270974087a3a983907375a1a471a37143717031) = box27686_25_gram205_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b1988793b193b7a8b3989873527391735371a04140313270974087a3a983907375a1a471a37143717031 box27686_25_gram205_run0_eq (box27686_25_gram205_run32_eq)

def box27686_25_gram205 : Tree 12 := .close 33 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b1988793b193b7a8b3989873527391735371a04140313270974087a3a983907375a1a471a37143717031
private theorem box27686_25_gram205_checked : box27686_25_gram205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram204_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram205_run (by decide +kernel)

private def box27686_25_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram204_right.bind (run row27686Orientation.signs 32 0xa3b9a3b8ba98b375b7a3ba93b793b573b375b783b3a9a9b8b7a8ba81a940b1988793b1939873917381739740b3988793987390735371a0414031974087a3a98375a1a471a37143717031))).map Grid.toRows)
private def box27686_25_gram206_run0 : Option (Grid 12) := box27686_25_gram206_run0Rows.map Grid.ofRows
private theorem box27686_25_gram206_run0_eq : (box27686_25_gram204_right.bind (run row27686Orientation.signs 32 0xa3b9a3b8ba98b375b7a3ba93b793b573b375b783b3a9a9b8b7a8ba81a940b1988793b1939873917381739740b3988793987390735371a0414031974087a3a98375a1a471a37143717031)) = box27686_25_gram206_run0 := by decide +kernel

private def box27686_25_gram206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram206_run0.bind (run row27686Orientation.signs 5 0xa3b9a3b8ba98b375b7a3))).map Grid.toRows)
private def box27686_25_gram206_run32 : Option (Grid 12) := box27686_25_gram206_run32Rows.map Grid.ofRows
private theorem box27686_25_gram206_run32_eq : (box27686_25_gram206_run0.bind (run row27686Orientation.signs 5 0xa3b9a3b8ba98b375b7a3)) = box27686_25_gram206_run32 := by decide +kernel

private theorem box27686_25_gram206_run : box27686_25_gram204_right.bind (run row27686Orientation.signs 37 0xa3b9a3b8ba98b375b7a3ba93b793b573b375b783b3a9a9b8b7a8ba81a940b1988793b1939873917381739740b3988793987390735371a0414031974087a3a98375a1a471a37143717031) = box27686_25_gram206_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xa3b9a3b8ba98b375b7a3ba93b793b573b375b783b3a9a9b8b7a8ba81a940b1988793b1939873917381739740b3988793987390735371a0414031974087a3a98375a1a471a37143717031 box27686_25_gram206_run0_eq (box27686_25_gram206_run32_eq)

def box27686_25_gram206 : Tree 12 := .close 37 0xa3b9a3b8ba98b375b7a3ba93b793b573b375b783b3a9a9b8b7a8ba81a940b1988793b1939873917381739740b3988793987390735371a0414031974087a3a98375a1a471a37143717031
private theorem box27686_25_gram206_checked : box27686_25_gram206.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram204_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram206_run (by decide +kernel)

def box27686_25_gram204 : Tree 12 := .split 13 0x984080a3879384938471a041984087a384938073a471a051a341 1 7 (-128706395954769) box27686_25_gram205 box27686_25_gram206
private theorem box27686_25_gram204_checked : box27686_25_gram204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram203_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram204_run box27686_25_gram204_left_eq box27686_25_gram204_right_eq box27686_25_gram205_checked box27686_25_gram206_checked

private def box27686_25_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram203_right.bind (run row27686Orientation.signs 16 0xb193b39898739173978387a38793a341984080a384938073a471a051a341a041))).map Grid.toRows)
private def box27686_25_gram207_run0 : Option (Grid 12) := box27686_25_gram207_run0Rows.map Grid.ofRows
private theorem box27686_25_gram207_run0_eq : (box27686_25_gram203_right.bind (run row27686Orientation.signs 16 0xb193b39898739173978387a38793a341984080a384938073a471a051a341a041)) = box27686_25_gram207_run0 := by decide +kernel

private theorem box27686_25_gram207_run : box27686_25_gram203_right.bind (run row27686Orientation.signs 16 0xb193b39898739173978387a38793a341984080a384938073a471a051a341a041) = box27686_25_gram207_run0 :=
  box27686_25_gram207_run0_eq

private def box27686_25_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram207_run0 0 0 1 7 (-128706395954769) false).map Grid.toRows)
private def box27686_25_gram207_left : Option (Grid 12) := box27686_25_gram207_leftRows.map Grid.ofRows
private theorem box27686_25_gram207_left_eq : splitChild? row27686Orientation.signs box27686_25_gram207_run0 0 0 1 7 (-128706395954769) false = box27686_25_gram207_left := by decide +kernel

private def box27686_25_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram207_run0 0 0 1 7 (-128706395954769) true).map Grid.toRows)
private def box27686_25_gram207_right : Option (Grid 12) := box27686_25_gram207_rightRows.map Grid.ofRows
private theorem box27686_25_gram207_right_eq : splitChild? row27686Orientation.signs box27686_25_gram207_run0 0 0 1 7 (-128706395954769) true = box27686_25_gram207_right := by decide +kernel

private def box27686_25_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram207_left.bind (run row27686Orientation.signs 32 0xb793b753b3a9a9b8b7a8b375b7a3b573ba81b781a9409740b7a8b398b1988793a9739873917381739073ba815371a0414031974087a38173907375a1a471a37143717031))).map Grid.toRows)
private def box27686_25_gram208_run0 : Option (Grid 12) := box27686_25_gram208_run0Rows.map Grid.ofRows
private theorem box27686_25_gram208_run0_eq : (box27686_25_gram207_left.bind (run row27686Orientation.signs 32 0xb793b753b3a9a9b8b7a8b375b7a3b573ba81b781a9409740b7a8b398b1988793a9739873917381739073ba815371a0414031974087a38173907375a1a471a37143717031)) = box27686_25_gram208_run0 := by decide +kernel

private def box27686_25_gram208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram208_run0.bind (run row27686Orientation.signs 2 0xb793b753))).map Grid.toRows)
private def box27686_25_gram208_run32 : Option (Grid 12) := box27686_25_gram208_run32Rows.map Grid.ofRows
private theorem box27686_25_gram208_run32_eq : (box27686_25_gram208_run0.bind (run row27686Orientation.signs 2 0xb793b753)) = box27686_25_gram208_run32 := by decide +kernel

private theorem box27686_25_gram208_run : box27686_25_gram207_left.bind (run row27686Orientation.signs 34 0xb793b753b3a9a9b8b7a8b375b7a3b573ba81b781a9409740b7a8b398b1988793a9739873917381739073ba815371a0414031974087a38173907375a1a471a37143717031) = box27686_25_gram208_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xb793b753b3a9a9b8b7a8b375b7a3b573ba81b781a9409740b7a8b398b1988793a9739873917381739073ba815371a0414031974087a38173907375a1a471a37143717031 box27686_25_gram208_run0_eq (box27686_25_gram208_run32_eq)

def box27686_25_gram208 : Tree 12 := .close 34 0xb793b753b3a9a9b8b7a8b375b7a3b573ba81b781a9409740b7a8b398b1988793a9739873917381739073ba815371a0414031974087a38173907375a1a471a37143717031
private theorem box27686_25_gram208_checked : box27686_25_gram208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram207_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram208_run (by decide +kernel)

private def box27686_25_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram207_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b781b3a9a9b8b7a8b1988793987391738173ba815371a9409740b19875a38793b19390839873a041804140313270974087a384939173a07375a1a471a37143717031))).map Grid.toRows)
private def box27686_25_gram209_run0 : Option (Grid 12) := box27686_25_gram209_run0Rows.map Grid.ofRows
private theorem box27686_25_gram209_run0_eq : (box27686_25_gram207_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b781b3a9a9b8b7a8b1988793987391738173ba815371a9409740b19875a38793b19390839873a041804140313270974087a384939173a07375a1a471a37143717031)) = box27686_25_gram209_run0 := by decide +kernel

private def box27686_25_gram209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram209_run0.bind (run row27686Orientation.signs 6 0x52b6b265b573b2735273b781))).map Grid.toRows)
private def box27686_25_gram209_run32 : Option (Grid 12) := box27686_25_gram209_run32Rows.map Grid.ofRows
private theorem box27686_25_gram209_run32_eq : (box27686_25_gram209_run0.bind (run row27686Orientation.signs 6 0x52b6b265b573b2735273b781)) = box27686_25_gram209_run32 := by decide +kernel

private theorem box27686_25_gram209_run : box27686_25_gram207_right.bind (run row27686Orientation.signs 38 0x52b6b265b573b2735273b781b3a9a9b8b7a8b1988793987391738173ba815371a9409740b19875a38793b19390839873a041804140313270974087a384939173a07375a1a471a37143717031) = box27686_25_gram209_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x52b6b265b573b2735273b781b3a9a9b8b7a8b1988793987391738173ba815371a9409740b19875a38793b19390839873a041804140313270974087a384939173a07375a1a471a37143717031 box27686_25_gram209_run0_eq (box27686_25_gram209_run32_eq)

def box27686_25_gram209 : Tree 12 := .close 38 0x52b6b265b573b2735273b781b3a9a9b8b7a8b1988793987391738173ba815371a9409740b19875a38793b19390839873a041804140313270974087a384939173a07375a1a471a37143717031
private theorem box27686_25_gram209_checked : box27686_25_gram209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram207_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram209_run (by decide +kernel)

def box27686_25_gram207 : Tree 12 := .split 16 0xb193b39898739173978387a38793a341984080a384938073a471a051a341a041 1 7 (-128706395954769) box27686_25_gram208 box27686_25_gram209
private theorem box27686_25_gram207_checked : box27686_25_gram207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram203_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram207_run box27686_25_gram207_left_eq box27686_25_gram207_right_eq box27686_25_gram208_checked box27686_25_gram209_checked

def box27686_25_gram203 : Tree 12 := .split 11 0x847184a7879398719740914087a39173a37143717031 1 10 (151885685685651) box27686_25_gram204 box27686_25_gram207
private theorem box27686_25_gram203_checked : box27686_25_gram203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram202_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram203_run box27686_25_gram203_left_eq box27686_25_gram203_right_eq box27686_25_gram204_checked box27686_25_gram207_checked

private def box27686_25_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram202_right.bind (run row27686Orientation.signs 8 0x8091917390738073974087a350737031))).map Grid.toRows)
private def box27686_25_gram210_run0 : Option (Grid 12) := box27686_25_gram210_run0Rows.map Grid.ofRows
private theorem box27686_25_gram210_run0_eq : (box27686_25_gram202_right.bind (run row27686Orientation.signs 8 0x8091917390738073974087a350737031)) = box27686_25_gram210_run0 := by decide +kernel

private theorem box27686_25_gram210_run : box27686_25_gram202_right.bind (run row27686Orientation.signs 8 0x8091917390738073974087a350737031) = box27686_25_gram210_run0 :=
  box27686_25_gram210_run0_eq

private def box27686_25_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram210_run0 0 0 1 10 (151885685685651) false).map Grid.toRows)
private def box27686_25_gram210_left : Option (Grid 12) := box27686_25_gram210_leftRows.map Grid.ofRows
private theorem box27686_25_gram210_left_eq : splitChild? row27686Orientation.signs box27686_25_gram210_run0 0 0 1 10 (151885685685651) false = box27686_25_gram210_left := by decide +kernel

private def box27686_25_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram210_run0 0 0 1 10 (151885685685651) true).map Grid.toRows)
private def box27686_25_gram210_right : Option (Grid 12) := box27686_25_gram210_rightRows.map Grid.ofRows
private theorem box27686_25_gram210_right_eq : splitChild? row27686Orientation.signs box27686_25_gram210_run0 0 0 1 10 (151885685685651) true = box27686_25_gram210_right := by decide +kernel

private def box27686_25_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram210_left.bind (run row27686Orientation.signs 13 0x84a78793984084a780a387938493a041987087a3a471a051a341))).map Grid.toRows)
private def box27686_25_gram211_run0 : Option (Grid 12) := box27686_25_gram211_run0Rows.map Grid.ofRows
private theorem box27686_25_gram211_run0_eq : (box27686_25_gram210_left.bind (run row27686Orientation.signs 13 0x84a78793984084a780a387938493a041987087a3a471a051a341)) = box27686_25_gram211_run0 := by decide +kernel

private theorem box27686_25_gram211_run : box27686_25_gram210_left.bind (run row27686Orientation.signs 13 0x84a78793984084a780a387938493a041987087a3a471a051a341) = box27686_25_gram211_run0 :=
  box27686_25_gram211_run0_eq

private def box27686_25_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram211_run0 0 0 1 7 (-128706395954769) false).map Grid.toRows)
private def box27686_25_gram211_left : Option (Grid 12) := box27686_25_gram211_leftRows.map Grid.ofRows
private theorem box27686_25_gram211_left_eq : splitChild? row27686Orientation.signs box27686_25_gram211_run0 0 0 1 7 (-128706395954769) false = box27686_25_gram211_left := by decide +kernel

private def box27686_25_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram211_run0 0 0 1 7 (-128706395954769) true).map Grid.toRows)
private def box27686_25_gram211_right : Option (Grid 12) := box27686_25_gram211_rightRows.map Grid.ofRows
private theorem box27686_25_gram211_right_eq : splitChild? row27686Orientation.signs box27686_25_gram211_run0 0 0 1 7 (-128706395954769) true = box27686_25_gram211_right := by decide +kernel

private def box27686_25_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram211_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b7a8b398b198b19398739173817390739740b39887a38793a98398735273a341a0414031327098409740807375a1a471847143717031))).map Grid.toRows)
private def box27686_25_gram212_run0 : Option (Grid 12) := box27686_25_gram212_run0Rows.map Grid.ofRows
private theorem box27686_25_gram212_run0_eq : (box27686_25_gram211_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b7a8b398b198b19398739173817390739740b39887a38793a98398735273a341a0414031327098409740807375a1a471847143717031)) = box27686_25_gram212_run0 := by decide +kernel

private def box27686_25_gram212_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram212_run0.bind (run row27686Orientation.signs 7 0x52b6b265b573b273b753b3a9a9b8))).map Grid.toRows)
private def box27686_25_gram212_run32 : Option (Grid 12) := box27686_25_gram212_run32Rows.map Grid.ofRows
private theorem box27686_25_gram212_run32_eq : (box27686_25_gram212_run0.bind (run row27686Orientation.signs 7 0x52b6b265b573b273b753b3a9a9b8)) = box27686_25_gram212_run32 := by decide +kernel

private theorem box27686_25_gram212_run : box27686_25_gram211_left.bind (run row27686Orientation.signs 39 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b7a8b398b198b19398739173817390739740b39887a38793a98398735273a341a0414031327098409740807375a1a471847143717031) = box27686_25_gram212_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b7a8b398b198b19398739173817390739740b39887a38793a98398735273a341a0414031327098409740807375a1a471847143717031 box27686_25_gram212_run0_eq (box27686_25_gram212_run32_eq)

def box27686_25_gram212 : Tree 12 := .close 39 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b7a8b398b198b19398739173817390739740b39887a38793a98398735273a341a0414031327098409740807375a1a471847143717031
private theorem box27686_25_gram212_checked : box27686_25_gram212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram211_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram212_run (by decide +kernel)

private def box27686_25_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram211_right.bind (run row27686Orientation.signs 9 0x4031984087a3849375a18471a37143719840))).map Grid.toRows)
private def box27686_25_gram213_run0 : Option (Grid 12) := box27686_25_gram213_run0Rows.map Grid.ofRows
private theorem box27686_25_gram213_run0_eq : (box27686_25_gram211_right.bind (run row27686Orientation.signs 9 0x4031984087a3849375a18471a37143719840)) = box27686_25_gram213_run0 := by decide +kernel

private theorem box27686_25_gram213_run : box27686_25_gram211_right.bind (run row27686Orientation.signs 9 0x4031984087a3849375a18471a37143719840) = box27686_25_gram213_run0 :=
  box27686_25_gram213_run0_eq

private def box27686_25_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram213_run0 0 0 3 7 (-9832174715745) false).map Grid.toRows)
private def box27686_25_gram213_left : Option (Grid 12) := box27686_25_gram213_leftRows.map Grid.ofRows
private theorem box27686_25_gram213_left_eq : splitChild? row27686Orientation.signs box27686_25_gram213_run0 0 0 3 7 (-9832174715745) false = box27686_25_gram213_left := by decide +kernel

private def box27686_25_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram213_run0 0 0 3 7 (-9832174715745) true).map Grid.toRows)
private def box27686_25_gram213_right : Option (Grid 12) := box27686_25_gram213_rightRows.map Grid.ofRows
private theorem box27686_25_gram213_right_eq : splitChild? row27686Orientation.signs box27686_25_gram213_run0 0 0 3 7 (-9832174715745) true = box27686_25_gram213_right := by decide +kernel

private def box27686_25_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram213_left.bind (run row27686Orientation.signs 30 0x52b6b265b573b273b781b3a9a9b8b7a8b398ba81b1988793b19398735273917381733270a9409740b39887a38793a9839873a0739073a37153717031))).map Grid.toRows)
private def box27686_25_gram214_run0 : Option (Grid 12) := box27686_25_gram214_run0Rows.map Grid.ofRows
private theorem box27686_25_gram214_run0_eq : (box27686_25_gram213_left.bind (run row27686Orientation.signs 30 0x52b6b265b573b273b781b3a9a9b8b7a8b398ba81b1988793b19398735273917381733270a9409740b39887a38793a9839873a0739073a37153717031)) = box27686_25_gram214_run0 := by decide +kernel

private theorem box27686_25_gram214_run : box27686_25_gram213_left.bind (run row27686Orientation.signs 30 0x52b6b265b573b273b781b3a9a9b8b7a8b398ba81b1988793b19398735273917381733270a9409740b39887a38793a9839873a0739073a37153717031) = box27686_25_gram214_run0 :=
  box27686_25_gram214_run0_eq

def box27686_25_gram214 : Tree 12 := .close 30 0x52b6b265b573b273b781b3a9a9b8b7a8b398ba81b1988793b19398735273917381733270a9409740b39887a38793a9839873a0739073a37153717031
private theorem box27686_25_gram214_checked : box27686_25_gram214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram213_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram214_run (by decide +kernel)

private def box27686_25_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram213_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a8ba81a940b398b1988793b193a98398735273917381739073403132709740b39887a387939873a0739073a371537143717031))).map Grid.toRows)
private def box27686_25_gram215_run0 : Option (Grid 12) := box27686_25_gram215_run0Rows.map Grid.ofRows
private theorem box27686_25_gram215_run0_eq : (box27686_25_gram213_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a8ba81a940b398b1988793b193a98398735273917381739073403132709740b39887a387939873a0739073a371537143717031)) = box27686_25_gram215_run0 := by decide +kernel

private def box27686_25_gram215_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram215_run0.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_25_gram215_run32 : Option (Grid 12) := box27686_25_gram215_run32Rows.map Grid.ofRows
private theorem box27686_25_gram215_run32_eq : (box27686_25_gram215_run0.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_25_gram215_run32 := by decide +kernel

private theorem box27686_25_gram215_run : box27686_25_gram213_right.bind (run row27686Orientation.signs 33 0x52b6b265b573b273b781b3a9a9b8b7a8ba81a940b398b1988793b193a98398735273917381739073403132709740b39887a387939873a0739073a371537143717031) = box27686_25_gram215_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x52b6b265b573b273b781b3a9a9b8b7a8ba81a940b398b1988793b193a98398735273917381739073403132709740b39887a387939873a0739073a371537143717031 box27686_25_gram215_run0_eq (box27686_25_gram215_run32_eq)

def box27686_25_gram215 : Tree 12 := .close 33 0x52b6b265b573b273b781b3a9a9b8b7a8ba81a940b398b1988793b193a98398735273917381739073403132709740b39887a387939873a0739073a371537143717031
private theorem box27686_25_gram215_checked : box27686_25_gram215.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram213_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram215_run (by decide +kernel)

def box27686_25_gram213 : Tree 12 := .split 9 0x4031984087a3849375a18471a37143719840 3 7 (-9832174715745) box27686_25_gram214 box27686_25_gram215
private theorem box27686_25_gram213_checked : box27686_25_gram213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram211_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram213_run box27686_25_gram213_left_eq box27686_25_gram213_right_eq box27686_25_gram214_checked box27686_25_gram215_checked

def box27686_25_gram211 : Tree 12 := .split 13 0x84a78793984084a780a387938493a041987087a3a471a051a341 1 7 (-128706395954769) box27686_25_gram212 box27686_25_gram213
private theorem box27686_25_gram211_checked : box27686_25_gram211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram210_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram211_run box27686_25_gram211_left_eq box27686_25_gram211_right_eq box27686_25_gram212_checked box27686_25_gram213_checked

private def box27686_25_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram210_right.bind (run row27686Orientation.signs 9 0x87939840847184a787938493981080a3a041))).map Grid.toRows)
private def box27686_25_gram216_run0 : Option (Grid 12) := box27686_25_gram216_run0Rows.map Grid.ofRows
private theorem box27686_25_gram216_run0_eq : (box27686_25_gram210_right.bind (run row27686Orientation.signs 9 0x87939840847184a787938493981080a3a041)) = box27686_25_gram216_run0 := by decide +kernel

private theorem box27686_25_gram216_run : box27686_25_gram210_right.bind (run row27686Orientation.signs 9 0x87939840847184a787938493981080a3a041) = box27686_25_gram216_run0 :=
  box27686_25_gram216_run0_eq

private def box27686_25_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram216_run0 0 0 1 7 (-128706395954769) false).map Grid.toRows)
private def box27686_25_gram216_left : Option (Grid 12) := box27686_25_gram216_leftRows.map Grid.ofRows
private theorem box27686_25_gram216_left_eq : splitChild? row27686Orientation.signs box27686_25_gram216_run0 0 0 1 7 (-128706395954769) false = box27686_25_gram216_left := by decide +kernel

private def box27686_25_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram216_run0 0 0 1 7 (-128706395954769) true).map Grid.toRows)
private def box27686_25_gram216_right : Option (Grid 12) := box27686_25_gram216_rightRows.map Grid.ofRows
private theorem box27686_25_gram216_right_eq : splitChild? row27686Orientation.signs box27686_25_gram216_run0 0 0 1 7 (-128706395954769) true = box27686_25_gram216_right := by decide +kernel

private def box27686_25_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram216_left.bind (run row27686Orientation.signs 32 0xb175b574b17475b3b793b493b75354a1b3a9a9b8b7a8b375ba81b781a940b7a8b1988793b193ba839873917381739073a05150319740b39887a38793a98398735371a3414031974087a375a1a471a37143717031))).map Grid.toRows)
private def box27686_25_gram217_run0 : Option (Grid 12) := box27686_25_gram217_run0Rows.map Grid.ofRows
private theorem box27686_25_gram217_run0_eq : (box27686_25_gram216_left.bind (run row27686Orientation.signs 32 0xb175b574b17475b3b793b493b75354a1b3a9a9b8b7a8b375ba81b781a940b7a8b1988793b193ba839873917381739073a05150319740b39887a38793a98398735371a3414031974087a375a1a471a37143717031)) = box27686_25_gram217_run0 := by decide +kernel

private def box27686_25_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram217_run0.bind (run row27686Orientation.signs 10 0xb175b574b17475b3b793b493b75354a1b3a9a9b8))).map Grid.toRows)
private def box27686_25_gram217_run32 : Option (Grid 12) := box27686_25_gram217_run32Rows.map Grid.ofRows
private theorem box27686_25_gram217_run32_eq : (box27686_25_gram217_run0.bind (run row27686Orientation.signs 10 0xb175b574b17475b3b793b493b75354a1b3a9a9b8)) = box27686_25_gram217_run32 := by decide +kernel

private theorem box27686_25_gram217_run : box27686_25_gram216_left.bind (run row27686Orientation.signs 42 0xb175b574b17475b3b793b493b75354a1b3a9a9b8b7a8b375ba81b781a940b7a8b1988793b193ba839873917381739073a05150319740b39887a38793a98398735371a3414031974087a375a1a471a37143717031) = box27686_25_gram217_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xb175b574b17475b3b793b493b75354a1b3a9a9b8b7a8b375ba81b781a940b7a8b1988793b193ba839873917381739073a05150319740b39887a38793a98398735371a3414031974087a375a1a471a37143717031 box27686_25_gram217_run0_eq (box27686_25_gram217_run32_eq)

def box27686_25_gram217 : Tree 12 := .close 42 0xb175b574b17475b3b793b493b75354a1b3a9a9b8b7a8b375ba81b781a940b7a8b1988793b193ba839873917381739073a05150319740b39887a38793a98398735371a3414031974087a375a1a471a37143717031
private theorem box27686_25_gram217_checked : box27686_25_gram217.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram216_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram217_run (by decide +kernel)

private def box27686_25_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram216_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b73252b6b265b7a3b573b273b781b3a9a9b8b7a8ba81a940b198b19398735273917381739073a051503197409140b39887a375a38793a983978398735371a34140313270974087a3907375a1a471a37143717031))).map Grid.toRows)
private def box27686_25_gram218_run0 : Option (Grid 12) := box27686_25_gram218_run0Rows.map Grid.ofRows
private theorem box27686_25_gram218_run0_eq : (box27686_25_gram216_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b73252b6b265b7a3b573b273b781b3a9a9b8b7a8ba81a940b198b19398735273917381739073a051503197409140b39887a375a38793a983978398735371a34140313270974087a3907375a1a471a37143717031)) = box27686_25_gram218_run0 := by decide +kernel

private def box27686_25_gram218_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram218_run0.bind (run row27686Orientation.signs 14 0x52b6b265b573b273b73252b6b265b7a3b573b273b781b3a9a9b8b7a8))).map Grid.toRows)
private def box27686_25_gram218_run32 : Option (Grid 12) := box27686_25_gram218_run32Rows.map Grid.ofRows
private theorem box27686_25_gram218_run32_eq : (box27686_25_gram218_run0.bind (run row27686Orientation.signs 14 0x52b6b265b573b273b73252b6b265b7a3b573b273b781b3a9a9b8b7a8)) = box27686_25_gram218_run32 := by decide +kernel

private theorem box27686_25_gram218_run : box27686_25_gram216_right.bind (run row27686Orientation.signs 46 0x52b6b265b573b273b73252b6b265b7a3b573b273b781b3a9a9b8b7a8ba81a940b198b19398735273917381739073a051503197409140b39887a375a38793a983978398735371a34140313270974087a3907375a1a471a37143717031) = box27686_25_gram218_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x52b6b265b573b273b73252b6b265b7a3b573b273b781b3a9a9b8b7a8ba81a940b198b19398735273917381739073a051503197409140b39887a375a38793a983978398735371a34140313270974087a3907375a1a471a37143717031 box27686_25_gram218_run0_eq (box27686_25_gram218_run32_eq)

def box27686_25_gram218 : Tree 12 := .close 46 0x52b6b265b573b273b73252b6b265b7a3b573b273b781b3a9a9b8b7a8ba81a940b198b19398735273917381739073a051503197409140b39887a375a38793a983978398735371a34140313270974087a3907375a1a471a37143717031
private theorem box27686_25_gram218_checked : box27686_25_gram218.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram216_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram218_run (by decide +kernel)

def box27686_25_gram216 : Tree 12 := .split 9 0x87939840847184a787938493981080a3a041 1 7 (-128706395954769) box27686_25_gram217 box27686_25_gram218
private theorem box27686_25_gram216_checked : box27686_25_gram216.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram210_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram216_run box27686_25_gram216_left_eq box27686_25_gram216_right_eq box27686_25_gram217_checked box27686_25_gram218_checked

def box27686_25_gram210 : Tree 12 := .split 8 0x8091917390738073974087a350737031 1 10 (151885685685651) box27686_25_gram211 box27686_25_gram216
private theorem box27686_25_gram210_checked : box27686_25_gram210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram202_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram210_run box27686_25_gram210_left_eq box27686_25_gram210_right_eq box27686_25_gram211_checked box27686_25_gram216_checked

def box27686_25_gram202 : Tree 12 := .split 8 0x97409741a34140319143a47143717031 3 7 (-15735491598025) box27686_25_gram203 box27686_25_gram210
private theorem box27686_25_gram202_checked : box27686_25_gram202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram190_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram202_run box27686_25_gram202_left_eq box27686_25_gram202_right_eq box27686_25_gram203_checked box27686_25_gram210_checked

def box27686_25_gram190 : Tree 12 := .split 3 0x437575a154a1 1 7 (-139550024769679) box27686_25_gram191 box27686_25_gram202
theorem box27686_25_gram190_checked : box27686_25_gram190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram168_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram190_run box27686_25_gram190_left_eq box27686_25_gram190_right_eq box27686_25_gram191_checked box27686_25_gram202_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
