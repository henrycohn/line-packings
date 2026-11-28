module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_26_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram170_right.bind (run row27686Orientation.signs 3 0x437575a154a1))).map Grid.toRows)
private def box27686_26_gram194_run0 : Option (Grid 12) := box27686_26_gram194_run0Rows.map Grid.ofRows
private theorem box27686_26_gram194_run0_eq : (box27686_26_gram170_right.bind (run row27686Orientation.signs 3 0x437575a154a1)) = box27686_26_gram194_run0 := by decide +kernel

private theorem box27686_26_gram194_run : box27686_26_gram170_right.bind (run row27686Orientation.signs 3 0x437575a154a1) = box27686_26_gram194_run0 :=
  box27686_26_gram194_run0_eq

private def box27686_26_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram194_run0 0 0 1 7 (-139544374338108) false).map Grid.toRows)
private def box27686_26_gram194_left : Option (Grid 12) := box27686_26_gram194_leftRows.map Grid.ofRows
private theorem box27686_26_gram194_left_eq : splitChild? row27686Orientation.signs box27686_26_gram194_run0 0 0 1 7 (-139544374338108) false = box27686_26_gram194_left := by decide +kernel

private def box27686_26_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram194_run0 0 0 1 7 (-139544374338108) true).map Grid.toRows)
private def box27686_26_gram194_right : Option (Grid 12) := box27686_26_gram194_rightRows.map Grid.ofRows
private theorem box27686_26_gram194_right_eq : splitChild? row27686Orientation.signs box27686_26_gram194_run0 0 0 1 7 (-139544374338108) true = box27686_26_gram194_right := by decide +kernel

private def box27686_26_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram194_left.bind (run row27686Orientation.signs 9 0x974087a3a34140319574a471437197417031))).map Grid.toRows)
private def box27686_26_gram195_run0 : Option (Grid 12) := box27686_26_gram195_run0Rows.map Grid.ofRows
private theorem box27686_26_gram195_run0_eq : (box27686_26_gram194_left.bind (run row27686Orientation.signs 9 0x974087a3a34140319574a471437197417031)) = box27686_26_gram195_run0 := by decide +kernel

private theorem box27686_26_gram195_run : box27686_26_gram194_left.bind (run row27686Orientation.signs 9 0x974087a3a34140319574a471437197417031) = box27686_26_gram195_run0 :=
  box27686_26_gram195_run0_eq

private def box27686_26_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram195_run0 0 0 3 7 (-15268202445207) false).map Grid.toRows)
private def box27686_26_gram195_left : Option (Grid 12) := box27686_26_gram195_leftRows.map Grid.ofRows
private theorem box27686_26_gram195_left_eq : splitChild? row27686Orientation.signs box27686_26_gram195_run0 0 0 3 7 (-15268202445207) false = box27686_26_gram195_left := by decide +kernel

private def box27686_26_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram195_run0 0 0 3 7 (-15268202445207) true).map Grid.toRows)
private def box27686_26_gram195_right : Option (Grid 12) := box27686_26_gram195_rightRows.map Grid.ofRows
private theorem box27686_26_gram195_right_eq : splitChild? row27686Orientation.signs box27686_26_gram195_run0 0 0 3 7 (-15268202445207) true = box27686_26_gram195_right := by decide +kernel

private def box27686_26_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram195_left.bind (run row27686Orientation.signs 18 0x8793917390739870974087a380a38793a341a04140319870974090738073507343717031))).map Grid.toRows)
private def box27686_26_gram196_run0 : Option (Grid 12) := box27686_26_gram196_run0Rows.map Grid.ofRows
private theorem box27686_26_gram196_run0_eq : (box27686_26_gram195_left.bind (run row27686Orientation.signs 18 0x8793917390739870974087a380a38793a341a04140319870974090738073507343717031)) = box27686_26_gram196_run0 := by decide +kernel

private theorem box27686_26_gram196_run : box27686_26_gram195_left.bind (run row27686Orientation.signs 18 0x8793917390739870974087a380a38793a341a04140319870974090738073507343717031) = box27686_26_gram196_run0 :=
  box27686_26_gram196_run0_eq

private def box27686_26_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram196_run0 0 0 1 10 (152183712950925) false).map Grid.toRows)
private def box27686_26_gram196_left : Option (Grid 12) := box27686_26_gram196_leftRows.map Grid.ofRows
private theorem box27686_26_gram196_left_eq : splitChild? row27686Orientation.signs box27686_26_gram196_run0 0 0 1 10 (152183712950925) false = box27686_26_gram196_left := by decide +kernel

private def box27686_26_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram196_run0 0 0 1 10 (152183712950925) true).map Grid.toRows)
private def box27686_26_gram196_right : Option (Grid 12) := box27686_26_gram196_rightRows.map Grid.ofRows
private theorem box27686_26_gram196_right_eq : splitChild? row27686Orientation.signs box27686_26_gram196_run0 0 0 1 10 (152183712950925) true = box27686_26_gram196_right := by decide +kernel

private def box27686_26_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram196_left.bind (run row27686Orientation.signs 10 0xb398987387a3a341a041987087a3a471a051a341))).map Grid.toRows)
private def box27686_26_gram197_run0 : Option (Grid 12) := box27686_26_gram197_run0Rows.map Grid.ofRows
private theorem box27686_26_gram197_run0_eq : (box27686_26_gram196_left.bind (run row27686Orientation.signs 10 0xb398987387a3a341a041987087a3a471a051a341)) = box27686_26_gram197_run0 := by decide +kernel

private theorem box27686_26_gram197_run : box27686_26_gram196_left.bind (run row27686Orientation.signs 10 0xb398987387a3a341a041987087a3a471a051a341) = box27686_26_gram197_run0 :=
  box27686_26_gram197_run0_eq

private def box27686_26_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram197_run0 0 0 1 7 (-150202171511054) false).map Grid.toRows)
private def box27686_26_gram197_left : Option (Grid 12) := box27686_26_gram197_leftRows.map Grid.ofRows
private theorem box27686_26_gram197_left_eq : splitChild? row27686Orientation.signs box27686_26_gram197_run0 0 0 1 7 (-150202171511054) false = box27686_26_gram197_left := by decide +kernel

private def box27686_26_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram197_run0 0 0 1 7 (-150202171511054) true).map Grid.toRows)
private def box27686_26_gram197_right : Option (Grid 12) := box27686_26_gram197_rightRows.map Grid.ofRows
private theorem box27686_26_gram197_right_eq : splitChild? row27686Orientation.signs box27686_26_gram197_run0 0 0 1 7 (-150202171511054) true = box27686_26_gram197_right := by decide +kernel

private def box27686_26_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram197_left.bind (run row27686Orientation.signs 16 0xa9b8ba81a940b198b1939873917381739073a04140319740a983a47143717031))).map Grid.toRows)
private def box27686_26_gram198_run0 : Option (Grid 12) := box27686_26_gram198_run0Rows.map Grid.ofRows
private theorem box27686_26_gram198_run0_eq : (box27686_26_gram197_left.bind (run row27686Orientation.signs 16 0xa9b8ba81a940b198b1939873917381739073a04140319740a983a47143717031)) = box27686_26_gram198_run0 := by decide +kernel

private theorem box27686_26_gram198_run : box27686_26_gram197_left.bind (run row27686Orientation.signs 16 0xa9b8ba81a940b198b1939873917381739073a04140319740a983a47143717031) = box27686_26_gram198_run0 :=
  box27686_26_gram198_run0_eq

def box27686_26_gram198 : Tree 12 := .close 16 0xa9b8ba81a940b198b1939873917381739073a04140319740a983a47143717031
private theorem box27686_26_gram198_checked : box27686_26_gram198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram197_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram198_run (by decide +kernel)

private def box27686_26_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram197_right.bind (run row27686Orientation.signs 32 0xb75475b3b783b483b573b75354a1b7817341a4904310b3a940a9a9b8b7a8b198879398739073ba815371a041a9409740b19887a38493b193a98391738173907375a1a471a37143717031))).map Grid.toRows)
private def box27686_26_gram199_run0 : Option (Grid 12) := box27686_26_gram199_run0Rows.map Grid.ofRows
private theorem box27686_26_gram199_run0_eq : (box27686_26_gram197_right.bind (run row27686Orientation.signs 32 0xb75475b3b783b483b573b75354a1b7817341a4904310b3a940a9a9b8b7a8b198879398739073ba815371a041a9409740b19887a38493b193a98391738173907375a1a471a37143717031)) = box27686_26_gram199_run0 := by decide +kernel

private def box27686_26_gram199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram199_run0.bind (run row27686Orientation.signs 5 0xb75475b3b783b483b573))).map Grid.toRows)
private def box27686_26_gram199_run32 : Option (Grid 12) := box27686_26_gram199_run32Rows.map Grid.ofRows
private theorem box27686_26_gram199_run32_eq : (box27686_26_gram199_run0.bind (run row27686Orientation.signs 5 0xb75475b3b783b483b573)) = box27686_26_gram199_run32 := by decide +kernel

private theorem box27686_26_gram199_run : box27686_26_gram197_right.bind (run row27686Orientation.signs 37 0xb75475b3b783b483b573b75354a1b7817341a4904310b3a940a9a9b8b7a8b198879398739073ba815371a041a9409740b19887a38493b193a98391738173907375a1a471a37143717031) = box27686_26_gram199_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xb75475b3b783b483b573b75354a1b7817341a4904310b3a940a9a9b8b7a8b198879398739073ba815371a041a9409740b19887a38493b193a98391738173907375a1a471a37143717031 box27686_26_gram199_run0_eq (box27686_26_gram199_run32_eq)

def box27686_26_gram199 : Tree 12 := .close 37 0xb75475b3b783b483b573b75354a1b7817341a4904310b3a940a9a9b8b7a8b198879398739073ba815371a041a9409740b19887a38493b193a98391738173907375a1a471a37143717031
private theorem box27686_26_gram199_checked : box27686_26_gram199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram197_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram199_run (by decide +kernel)

def box27686_26_gram197 : Tree 12 := .split 10 0xb398987387a3a341a041987087a3a471a051a341 1 7 (-150202171511054) box27686_26_gram198 box27686_26_gram199
private theorem box27686_26_gram197_checked : box27686_26_gram197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram196_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram197_run box27686_26_gram197_left_eq box27686_26_gram197_right_eq box27686_26_gram198_checked box27686_26_gram199_checked

private def box27686_26_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram196_right.bind (run row27686Orientation.signs 22 0x71a9917497a3a341a490a9b8ba81b198b19398738173a940b39887a3a9839873a341987087a3a451a051a341))).map Grid.toRows)
private def box27686_26_gram200_run0 : Option (Grid 12) := box27686_26_gram200_run0Rows.map Grid.ofRows
private theorem box27686_26_gram200_run0_eq : (box27686_26_gram196_right.bind (run row27686Orientation.signs 22 0x71a9917497a3a341a490a9b8ba81b198b19398738173a940b39887a3a9839873a341987087a3a451a051a341)) = box27686_26_gram200_run0 := by decide +kernel

private theorem box27686_26_gram200_run : box27686_26_gram196_right.bind (run row27686Orientation.signs 22 0x71a9917497a3a341a490a9b8ba81b198b19398738173a940b39887a3a9839873a341987087a3a451a051a341) = box27686_26_gram200_run0 :=
  box27686_26_gram200_run0_eq

def box27686_26_gram200 : Tree 12 := .close 22 0x71a9917497a3a341a490a9b8ba81b198b19398738173a940b39887a3a9839873a341987087a3a451a051a341
private theorem box27686_26_gram200_checked : box27686_26_gram200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram196_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram200_run (by decide +kernel)

def box27686_26_gram196 : Tree 12 := .split 18 0x8793917390739870974087a380a38793a341a04140319870974090738073507343717031 1 10 (152183712950925) box27686_26_gram197 box27686_26_gram200
private theorem box27686_26_gram196_checked : box27686_26_gram196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram195_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram196_run box27686_26_gram196_left_eq box27686_26_gram196_right_eq box27686_26_gram197_checked box27686_26_gram200_checked

private def box27686_26_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram195_right.bind (run row27686Orientation.signs 12 0x879398708793917390739870974087a39073807350737031))).map Grid.toRows)
private def box27686_26_gram201_run0 : Option (Grid 12) := box27686_26_gram201_run0Rows.map Grid.ofRows
private theorem box27686_26_gram201_run0_eq : (box27686_26_gram195_right.bind (run row27686Orientation.signs 12 0x879398708793917390739870974087a39073807350737031)) = box27686_26_gram201_run0 := by decide +kernel

private theorem box27686_26_gram201_run : box27686_26_gram195_right.bind (run row27686Orientation.signs 12 0x879398708793917390739870974087a39073807350737031) = box27686_26_gram201_run0 :=
  box27686_26_gram201_run0_eq

private def box27686_26_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram201_run0 0 0 1 10 (152183712950925) false).map Grid.toRows)
private def box27686_26_gram201_left : Option (Grid 12) := box27686_26_gram201_leftRows.map Grid.ofRows
private theorem box27686_26_gram201_left_eq : splitChild? row27686Orientation.signs box27686_26_gram201_run0 0 0 1 10 (152183712950925) false = box27686_26_gram201_left := by decide +kernel

private def box27686_26_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram201_run0 0 0 1 10 (152183712950925) true).map Grid.toRows)
private def box27686_26_gram201_right : Option (Grid 12) := box27686_26_gram201_rightRows.map Grid.ofRows
private theorem box27686_26_gram201_right_eq : splitChild? row27686Orientation.signs box27686_26_gram201_run0 0 0 1 10 (152183712950925) true = box27686_26_gram201_right := by decide +kernel

private def box27686_26_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram201_left.bind (run row27686Orientation.signs 6 0xb398987387a3a341a471a051))).map Grid.toRows)
private def box27686_26_gram202_run0 : Option (Grid 12) := box27686_26_gram202_run0Rows.map Grid.ofRows
private theorem box27686_26_gram202_run0_eq : (box27686_26_gram201_left.bind (run row27686Orientation.signs 6 0xb398987387a3a341a471a051)) = box27686_26_gram202_run0 := by decide +kernel

private theorem box27686_26_gram202_run : box27686_26_gram201_left.bind (run row27686Orientation.signs 6 0xb398987387a3a341a471a051) = box27686_26_gram202_run0 :=
  box27686_26_gram202_run0_eq

private def box27686_26_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram202_run0 0 0 1 7 (-150202171511054) false).map Grid.toRows)
private def box27686_26_gram202_left : Option (Grid 12) := box27686_26_gram202_leftRows.map Grid.ofRows
private theorem box27686_26_gram202_left_eq : splitChild? row27686Orientation.signs box27686_26_gram202_run0 0 0 1 7 (-150202171511054) false = box27686_26_gram202_left := by decide +kernel

private def box27686_26_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram202_run0 0 0 1 7 (-150202171511054) true).map Grid.toRows)
private def box27686_26_gram202_right : Option (Grid 12) := box27686_26_gram202_rightRows.map Grid.ofRows
private theorem box27686_26_gram202_right_eq : splitChild? row27686Orientation.signs box27686_26_gram202_run0 0 0 1 7 (-150202171511054) true = box27686_26_gram202_right := by decide +kernel

private def box27686_26_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram202_left.bind (run row27686Orientation.signs 25 0xb9a8ba98a9839873ba81a341a490a9409740b19887a3b1938193a983987391739073a341a0414031a3709740a47143717031))).map Grid.toRows)
private def box27686_26_gram203_run0 : Option (Grid 12) := box27686_26_gram203_run0Rows.map Grid.ofRows
private theorem box27686_26_gram203_run0_eq : (box27686_26_gram202_left.bind (run row27686Orientation.signs 25 0xb9a8ba98a9839873ba81a341a490a9409740b19887a3b1938193a983987391739073a341a0414031a3709740a47143717031)) = box27686_26_gram203_run0 := by decide +kernel

private theorem box27686_26_gram203_run : box27686_26_gram202_left.bind (run row27686Orientation.signs 25 0xb9a8ba98a9839873ba81a341a490a9409740b19887a3b1938193a983987391739073a341a0414031a3709740a47143717031) = box27686_26_gram203_run0 :=
  box27686_26_gram203_run0_eq

def box27686_26_gram203 : Tree 12 := .close 25 0xb9a8ba98a9839873ba81a341a490a9409740b19887a3b1938193a983987391739073a341a0414031a3709740a47143717031
private theorem box27686_26_gram203_checked : box27686_26_gram203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram202_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram203_run (by decide +kernel)

private def box27686_26_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram202_right.bind (run row27686Orientation.signs 18 0x40a9a9b8ba81a940b198b193a983987391738173a0414031974087a3a471a37143717031))).map Grid.toRows)
private def box27686_26_gram204_run0 : Option (Grid 12) := box27686_26_gram204_run0Rows.map Grid.ofRows
private theorem box27686_26_gram204_run0_eq : (box27686_26_gram202_right.bind (run row27686Orientation.signs 18 0x40a9a9b8ba81a940b198b193a983987391738173a0414031974087a3a471a37143717031)) = box27686_26_gram204_run0 := by decide +kernel

private theorem box27686_26_gram204_run : box27686_26_gram202_right.bind (run row27686Orientation.signs 18 0x40a9a9b8ba81a940b198b193a983987391738173a0414031974087a3a471a37143717031) = box27686_26_gram204_run0 :=
  box27686_26_gram204_run0_eq

def box27686_26_gram204 : Tree 12 := .close 18 0x40a9a9b8ba81a940b198b193a983987391738173a0414031974087a3a471a37143717031
private theorem box27686_26_gram204_checked : box27686_26_gram204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram202_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram204_run (by decide +kernel)

def box27686_26_gram202 : Tree 12 := .split 6 0xb398987387a3a341a471a051 1 7 (-150202171511054) box27686_26_gram203 box27686_26_gram204
private theorem box27686_26_gram202_checked : box27686_26_gram202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram201_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram202_run box27686_26_gram202_left_eq box27686_26_gram202_right_eq box27686_26_gram203_checked box27686_26_gram204_checked

private def box27686_26_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram201_right.bind (run row27686Orientation.signs 32 0x803181b9b1a5917497a38193b5739173a34197a0a490b3a9a9b8b7a8ba81b781b198b19381939873b39891a587a398738073a351a9405371951087a3a983957375a1a471a051a341a041))).map Grid.toRows)
private def box27686_26_gram205_run0 : Option (Grid 12) := box27686_26_gram205_run0Rows.map Grid.ofRows
private theorem box27686_26_gram205_run0_eq : (box27686_26_gram201_right.bind (run row27686Orientation.signs 32 0x803181b9b1a5917497a38193b5739173a34197a0a490b3a9a9b8b7a8ba81b781b198b19381939873b39891a587a398738073a351a9405371951087a3a983957375a1a471a051a341a041)) = box27686_26_gram205_run0 := by decide +kernel

private def box27686_26_gram205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram205_run0.bind (run row27686Orientation.signs 5 0x803181b9b1a5917497a3))).map Grid.toRows)
private def box27686_26_gram205_run32 : Option (Grid 12) := box27686_26_gram205_run32Rows.map Grid.ofRows
private theorem box27686_26_gram205_run32_eq : (box27686_26_gram205_run0.bind (run row27686Orientation.signs 5 0x803181b9b1a5917497a3)) = box27686_26_gram205_run32 := by decide +kernel

private theorem box27686_26_gram205_run : box27686_26_gram201_right.bind (run row27686Orientation.signs 37 0x803181b9b1a5917497a38193b5739173a34197a0a490b3a9a9b8b7a8ba81b781b198b19381939873b39891a587a398738073a351a9405371951087a3a983957375a1a471a051a341a041) = box27686_26_gram205_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x803181b9b1a5917497a38193b5739173a34197a0a490b3a9a9b8b7a8ba81b781b198b19381939873b39891a587a398738073a351a9405371951087a3a983957375a1a471a051a341a041 box27686_26_gram205_run0_eq (box27686_26_gram205_run32_eq)

def box27686_26_gram205 : Tree 12 := .close 37 0x803181b9b1a5917497a38193b5739173a34197a0a490b3a9a9b8b7a8ba81b781b198b19381939873b39891a587a398738073a351a9405371951087a3a983957375a1a471a051a341a041
private theorem box27686_26_gram205_checked : box27686_26_gram205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram201_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram205_run (by decide +kernel)

def box27686_26_gram201 : Tree 12 := .split 12 0x879398708793917390739870974087a39073807350737031 1 10 (152183712950925) box27686_26_gram202 box27686_26_gram205
private theorem box27686_26_gram201_checked : box27686_26_gram201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram195_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram201_run box27686_26_gram201_left_eq box27686_26_gram201_right_eq box27686_26_gram202_checked box27686_26_gram205_checked

def box27686_26_gram195 : Tree 12 := .split 9 0x974087a3a34140319574a471437197417031 3 7 (-15268202445207) box27686_26_gram196 box27686_26_gram201
private theorem box27686_26_gram195_checked : box27686_26_gram195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram194_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram195_run box27686_26_gram195_left_eq box27686_26_gram195_right_eq box27686_26_gram196_checked box27686_26_gram201_checked

private def box27686_26_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram194_right.bind (run row27686Orientation.signs 5 0x974140319143a4714371))).map Grid.toRows)
private def box27686_26_gram206_run0 : Option (Grid 12) := box27686_26_gram206_run0Rows.map Grid.ofRows
private theorem box27686_26_gram206_run0_eq : (box27686_26_gram194_right.bind (run row27686Orientation.signs 5 0x974140319143a4714371)) = box27686_26_gram206_run0 := by decide +kernel

private theorem box27686_26_gram206_run : box27686_26_gram194_right.bind (run row27686Orientation.signs 5 0x974140319143a4714371) = box27686_26_gram206_run0 :=
  box27686_26_gram206_run0_eq

private def box27686_26_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram206_run0 0 0 3 7 (-15268202445207) false).map Grid.toRows)
private def box27686_26_gram206_left : Option (Grid 12) := box27686_26_gram206_leftRows.map Grid.ofRows
private theorem box27686_26_gram206_left_eq : splitChild? row27686Orientation.signs box27686_26_gram206_run0 0 0 3 7 (-15268202445207) false = box27686_26_gram206_left := by decide +kernel

private def box27686_26_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram206_run0 0 0 3 7 (-15268202445207) true).map Grid.toRows)
private def box27686_26_gram206_right : Option (Grid 12) := box27686_26_gram206_rightRows.map Grid.ofRows
private theorem box27686_26_gram206_right_eq : splitChild? row27686Orientation.signs box27686_26_gram206_run0 0 0 3 7 (-15268202445207) true = box27686_26_gram206_right := by decide +kernel

private def box27686_26_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram206_left.bind (run row27686Orientation.signs 13 0x847184a7879398719173507340319740914087a3a37143717031))).map Grid.toRows)
private def box27686_26_gram207_run0 : Option (Grid 12) := box27686_26_gram207_run0Rows.map Grid.ofRows
private theorem box27686_26_gram207_run0_eq : (box27686_26_gram206_left.bind (run row27686Orientation.signs 13 0x847184a7879398719173507340319740914087a3a37143717031)) = box27686_26_gram207_run0 := by decide +kernel

private theorem box27686_26_gram207_run : box27686_26_gram206_left.bind (run row27686Orientation.signs 13 0x847184a7879398719173507340319740914087a3a37143717031) = box27686_26_gram207_run0 :=
  box27686_26_gram207_run0_eq

private def box27686_26_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram207_run0 0 0 1 10 (152183712950925) false).map Grid.toRows)
private def box27686_26_gram207_left : Option (Grid 12) := box27686_26_gram207_leftRows.map Grid.ofRows
private theorem box27686_26_gram207_left_eq : splitChild? row27686Orientation.signs box27686_26_gram207_run0 0 0 1 10 (152183712950925) false = box27686_26_gram207_left := by decide +kernel

private def box27686_26_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram207_run0 0 0 1 10 (152183712950925) true).map Grid.toRows)
private def box27686_26_gram207_right : Option (Grid 12) := box27686_26_gram207_rightRows.map Grid.ofRows
private theorem box27686_26_gram207_right_eq : splitChild? row27686Orientation.signs box27686_26_gram207_run0 0 0 1 10 (152183712950925) true = box27686_26_gram207_right := by decide +kernel

private def box27686_26_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram207_left.bind (run row27686Orientation.signs 13 0x984080a3849380738471a041984087a380a38493a471a051a341))).map Grid.toRows)
private def box27686_26_gram208_run0 : Option (Grid 12) := box27686_26_gram208_run0Rows.map Grid.ofRows
private theorem box27686_26_gram208_run0_eq : (box27686_26_gram207_left.bind (run row27686Orientation.signs 13 0x984080a3849380738471a041984087a380a38493a471a051a341)) = box27686_26_gram208_run0 := by decide +kernel

private theorem box27686_26_gram208_run : box27686_26_gram207_left.bind (run row27686Orientation.signs 13 0x984080a3849380738471a041984087a380a38493a471a051a341) = box27686_26_gram208_run0 :=
  box27686_26_gram208_run0_eq

private def box27686_26_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram208_run0 0 0 1 7 (-128886577165163) false).map Grid.toRows)
private def box27686_26_gram208_left : Option (Grid 12) := box27686_26_gram208_leftRows.map Grid.ofRows
private theorem box27686_26_gram208_left_eq : splitChild? row27686Orientation.signs box27686_26_gram208_run0 0 0 1 7 (-128886577165163) false = box27686_26_gram208_left := by decide +kernel

private def box27686_26_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram208_run0 0 0 1 7 (-128886577165163) true).map Grid.toRows)
private def box27686_26_gram208_right : Option (Grid 12) := box27686_26_gram208_rightRows.map Grid.ofRows
private theorem box27686_26_gram208_right_eq : splitChild? row27686Orientation.signs box27686_26_gram208_run0 0 0 1 7 (-128886577165163) true = box27686_26_gram208_right := by decide +kernel

private def box27686_26_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram208_left.bind (run row27686Orientation.signs 29 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b1988793b193b398987352739173a0413270974087a3a983907375a1a471a3717031))).map Grid.toRows)
private def box27686_26_gram209_run0 : Option (Grid 12) := box27686_26_gram209_run0Rows.map Grid.ofRows
private theorem box27686_26_gram209_run0_eq : (box27686_26_gram208_left.bind (run row27686Orientation.signs 29 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b1988793b193b398987352739173a0413270974087a3a983907375a1a471a3717031)) = box27686_26_gram209_run0 := by decide +kernel

private theorem box27686_26_gram209_run : box27686_26_gram208_left.bind (run row27686Orientation.signs 29 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b1988793b193b398987352739173a0413270974087a3a983907375a1a471a3717031) = box27686_26_gram209_run0 :=
  box27686_26_gram209_run0_eq

def box27686_26_gram209 : Tree 12 := .close 29 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b1988793b193b398987352739173a0413270974087a3a983907375a1a471a3717031
private theorem box27686_26_gram209_checked : box27686_26_gram209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram208_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram209_run (by decide +kernel)

private def box27686_26_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram208_right.bind (run row27686Orientation.signs 32 0xb791b731b3a9a9b8a3b891b8ba98b1a5b375b7a3ba93b793b573b173b732b3a9a9b8b7a8b375b265b783b573ba81b781b3a9a9b8b7a8b1988173ba81a940b1988793b193908398739173809197409140b39880a3a9839873527391735371a341a04140313270974087a3a073907375a1a471a37143717031))).map Grid.toRows)
private def box27686_26_gram210_run0 : Option (Grid 12) := box27686_26_gram210_run0Rows.map Grid.ofRows
private theorem box27686_26_gram210_run0_eq : (box27686_26_gram208_right.bind (run row27686Orientation.signs 32 0xb791b731b3a9a9b8a3b891b8ba98b1a5b375b7a3ba93b793b573b173b732b3a9a9b8b7a8b375b265b783b573ba81b781b3a9a9b8b7a8b1988173ba81a940b1988793b193908398739173809197409140b39880a3a9839873527391735371a341a04140313270974087a3a073907375a1a471a37143717031)) = box27686_26_gram210_run0 := by decide +kernel

private def box27686_26_gram210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram210_run0.bind (run row27686Orientation.signs 28 0xb791b731b3a9a9b8a3b891b8ba98b1a5b375b7a3ba93b793b573b173b732b3a9a9b8b7a8b375b265b783b573ba81b781b3a9a9b8b7a8b198))).map Grid.toRows)
private def box27686_26_gram210_run32 : Option (Grid 12) := box27686_26_gram210_run32Rows.map Grid.ofRows
private theorem box27686_26_gram210_run32_eq : (box27686_26_gram210_run0.bind (run row27686Orientation.signs 28 0xb791b731b3a9a9b8a3b891b8ba98b1a5b375b7a3ba93b793b573b173b732b3a9a9b8b7a8b375b265b783b573ba81b781b3a9a9b8b7a8b198)) = box27686_26_gram210_run32 := by decide +kernel

private theorem box27686_26_gram210_run : box27686_26_gram208_right.bind (run row27686Orientation.signs 60 0xb791b731b3a9a9b8a3b891b8ba98b1a5b375b7a3ba93b793b573b173b732b3a9a9b8b7a8b375b265b783b573ba81b781b3a9a9b8b7a8b1988173ba81a940b1988793b193908398739173809197409140b39880a3a9839873527391735371a341a04140313270974087a3a073907375a1a471a37143717031) = box27686_26_gram210_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0xb791b731b3a9a9b8a3b891b8ba98b1a5b375b7a3ba93b793b573b173b732b3a9a9b8b7a8b375b265b783b573ba81b781b3a9a9b8b7a8b1988173ba81a940b1988793b193908398739173809197409140b39880a3a9839873527391735371a341a04140313270974087a3a073907375a1a471a37143717031 box27686_26_gram210_run0_eq (box27686_26_gram210_run32_eq)

def box27686_26_gram210 : Tree 12 := .close 60 0xb791b731b3a9a9b8a3b891b8ba98b1a5b375b7a3ba93b793b573b173b732b3a9a9b8b7a8b375b265b783b573ba81b781b3a9a9b8b7a8b1988173ba81a940b1988793b193908398739173809197409140b39880a3a9839873527391735371a341a04140313270974087a3a073907375a1a471a37143717031
private theorem box27686_26_gram210_checked : box27686_26_gram210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram208_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram210_run (by decide +kernel)

def box27686_26_gram208 : Tree 12 := .split 13 0x984080a3849380738471a041984087a380a38493a471a051a341 1 7 (-128886577165163) box27686_26_gram209 box27686_26_gram210
private theorem box27686_26_gram208_checked : box27686_26_gram208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram207_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram208_run box27686_26_gram208_left_eq box27686_26_gram208_right_eq box27686_26_gram209_checked box27686_26_gram210_checked

private def box27686_26_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram207_right.bind (run row27686Orientation.signs 16 0x9740b193b398987387a380a38793a341a041984080a384938073a471a051a041))).map Grid.toRows)
private def box27686_26_gram211_run0 : Option (Grid 12) := box27686_26_gram211_run0Rows.map Grid.ofRows
private theorem box27686_26_gram211_run0_eq : (box27686_26_gram207_right.bind (run row27686Orientation.signs 16 0x9740b193b398987387a380a38793a341a041984080a384938073a471a051a041)) = box27686_26_gram211_run0 := by decide +kernel

private theorem box27686_26_gram211_run : box27686_26_gram207_right.bind (run row27686Orientation.signs 16 0x9740b193b398987387a380a38793a341a041984080a384938073a471a051a041) = box27686_26_gram211_run0 :=
  box27686_26_gram211_run0_eq

private def box27686_26_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram211_run0 0 0 1 7 (-128886577165163) false).map Grid.toRows)
private def box27686_26_gram211_left : Option (Grid 12) := box27686_26_gram211_leftRows.map Grid.ofRows
private theorem box27686_26_gram211_left_eq : splitChild? row27686Orientation.signs box27686_26_gram211_run0 0 0 1 7 (-128886577165163) false = box27686_26_gram211_left := by decide +kernel

private def box27686_26_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram211_run0 0 0 1 7 (-128886577165163) true).map Grid.toRows)
private def box27686_26_gram211_right : Option (Grid 12) := box27686_26_gram211_rightRows.map Grid.ofRows
private theorem box27686_26_gram211_right_eq : splitChild? row27686Orientation.signs box27686_26_gram211_run0 0 0 1 7 (-128886577165163) true = box27686_26_gram211_right := by decide +kernel

private def box27686_26_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram211_left.bind (run row27686Orientation.signs 29 0xb793b753b3a9a9b8b7a8b375b7a3ba81b781a940b7a8b398b1988793a9739873917381739073ba81a041974087a38173907375a1a471a3717031))).map Grid.toRows)
private def box27686_26_gram212_run0 : Option (Grid 12) := box27686_26_gram212_run0Rows.map Grid.ofRows
private theorem box27686_26_gram212_run0_eq : (box27686_26_gram211_left.bind (run row27686Orientation.signs 29 0xb793b753b3a9a9b8b7a8b375b7a3ba81b781a940b7a8b398b1988793a9739873917381739073ba81a041974087a38173907375a1a471a3717031)) = box27686_26_gram212_run0 := by decide +kernel

private theorem box27686_26_gram212_run : box27686_26_gram211_left.bind (run row27686Orientation.signs 29 0xb793b753b3a9a9b8b7a8b375b7a3ba81b781a940b7a8b398b1988793a9739873917381739073ba81a041974087a38173907375a1a471a3717031) = box27686_26_gram212_run0 :=
  box27686_26_gram212_run0_eq

def box27686_26_gram212 : Tree 12 := .close 29 0xb793b753b3a9a9b8b7a8b375b7a3ba81b781a940b7a8b398b1988793a9739873917381739073ba81a041974087a38173907375a1a471a3717031
private theorem box27686_26_gram212_checked : box27686_26_gram212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram211_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram212_run (by decide +kernel)

private def box27686_26_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram211_right.bind (run row27686Orientation.signs 32 0x803181b991b8b1a5917497a3b5738173b732b3a9a9b8b7a8b375b265b7a387939873b5735273ba81b781537132a0a9409740b7a8b398b19875a390a380a387939873a27391738173ba815371a04140313270a940974087a3b193a983908391738173a073807375a1a471a37143717031))).map Grid.toRows)
private def box27686_26_gram213_run0 : Option (Grid 12) := box27686_26_gram213_run0Rows.map Grid.ofRows
private theorem box27686_26_gram213_run0_eq : (box27686_26_gram211_right.bind (run row27686Orientation.signs 32 0x803181b991b8b1a5917497a3b5738173b732b3a9a9b8b7a8b375b265b7a387939873b5735273ba81b781537132a0a9409740b7a8b398b19875a390a380a387939873a27391738173ba815371a04140313270a940974087a3b193a983908391738173a073807375a1a471a37143717031)) = box27686_26_gram213_run0 := by decide +kernel

private def box27686_26_gram213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram213_run0.bind (run row27686Orientation.signs 24 0x803181b991b8b1a5917497a3b5738173b732b3a9a9b8b7a8b375b265b7a387939873b5735273ba81b781537132a0a940))).map Grid.toRows)
private def box27686_26_gram213_run32 : Option (Grid 12) := box27686_26_gram213_run32Rows.map Grid.ofRows
private theorem box27686_26_gram213_run32_eq : (box27686_26_gram213_run0.bind (run row27686Orientation.signs 24 0x803181b991b8b1a5917497a3b5738173b732b3a9a9b8b7a8b375b265b7a387939873b5735273ba81b781537132a0a940)) = box27686_26_gram213_run32 := by decide +kernel

private theorem box27686_26_gram213_run : box27686_26_gram211_right.bind (run row27686Orientation.signs 56 0x803181b991b8b1a5917497a3b5738173b732b3a9a9b8b7a8b375b265b7a387939873b5735273ba81b781537132a0a9409740b7a8b398b19875a390a380a387939873a27391738173ba815371a04140313270a940974087a3b193a983908391738173a073807375a1a471a37143717031) = box27686_26_gram213_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x803181b991b8b1a5917497a3b5738173b732b3a9a9b8b7a8b375b265b7a387939873b5735273ba81b781537132a0a9409740b7a8b398b19875a390a380a387939873a27391738173ba815371a04140313270a940974087a3b193a983908391738173a073807375a1a471a37143717031 box27686_26_gram213_run0_eq (box27686_26_gram213_run32_eq)

def box27686_26_gram213 : Tree 12 := .close 56 0x803181b991b8b1a5917497a3b5738173b732b3a9a9b8b7a8b375b265b7a387939873b5735273ba81b781537132a0a9409740b7a8b398b19875a390a380a387939873a27391738173ba815371a04140313270a940974087a3b193a983908391738173a073807375a1a471a37143717031
private theorem box27686_26_gram213_checked : box27686_26_gram213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram211_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram213_run (by decide +kernel)

def box27686_26_gram211 : Tree 12 := .split 16 0x9740b193b398987387a380a38793a341a041984080a384938073a471a051a041 1 7 (-128886577165163) box27686_26_gram212 box27686_26_gram213
private theorem box27686_26_gram211_checked : box27686_26_gram211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram207_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram211_run box27686_26_gram211_left_eq box27686_26_gram211_right_eq box27686_26_gram212_checked box27686_26_gram213_checked

def box27686_26_gram207 : Tree 12 := .split 13 0x847184a7879398719173507340319740914087a3a37143717031 1 10 (152183712950925) box27686_26_gram208 box27686_26_gram211
private theorem box27686_26_gram207_checked : box27686_26_gram207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram206_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram207_run box27686_26_gram207_left_eq box27686_26_gram207_right_eq box27686_26_gram208_checked box27686_26_gram211_checked

private def box27686_26_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram206_right.bind (run row27686Orientation.signs 6 0x907380919173974050737031))).map Grid.toRows)
private def box27686_26_gram214_run0 : Option (Grid 12) := box27686_26_gram214_run0Rows.map Grid.ofRows
private theorem box27686_26_gram214_run0_eq : (box27686_26_gram206_right.bind (run row27686Orientation.signs 6 0x907380919173974050737031)) = box27686_26_gram214_run0 := by decide +kernel

private theorem box27686_26_gram214_run : box27686_26_gram206_right.bind (run row27686Orientation.signs 6 0x907380919173974050737031) = box27686_26_gram214_run0 :=
  box27686_26_gram214_run0_eq

private def box27686_26_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram214_run0 0 0 1 10 (152183712950925) false).map Grid.toRows)
private def box27686_26_gram214_left : Option (Grid 12) := box27686_26_gram214_leftRows.map Grid.ofRows
private theorem box27686_26_gram214_left_eq : splitChild? row27686Orientation.signs box27686_26_gram214_run0 0 0 1 10 (152183712950925) false = box27686_26_gram214_left := by decide +kernel

private def box27686_26_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram214_run0 0 0 1 10 (152183712950925) true).map Grid.toRows)
private def box27686_26_gram214_right : Option (Grid 12) := box27686_26_gram214_rightRows.map Grid.ofRows
private theorem box27686_26_gram214_right_eq : splitChild? row27686Orientation.signs box27686_26_gram214_run0 0 0 1 10 (152183712950925) true = box27686_26_gram214_right := by decide +kernel

private def box27686_26_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram214_left.bind (run row27686Orientation.signs 9 0x84a78793987087a380a3a341a041a471a051))).map Grid.toRows)
private def box27686_26_gram215_run0 : Option (Grid 12) := box27686_26_gram215_run0Rows.map Grid.ofRows
private theorem box27686_26_gram215_run0_eq : (box27686_26_gram214_left.bind (run row27686Orientation.signs 9 0x84a78793987087a380a3a341a041a471a051)) = box27686_26_gram215_run0 := by decide +kernel

private theorem box27686_26_gram215_run : box27686_26_gram214_left.bind (run row27686Orientation.signs 9 0x84a78793987087a380a3a341a041a471a051) = box27686_26_gram215_run0 :=
  box27686_26_gram215_run0_eq

private def box27686_26_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram215_run0 0 0 1 7 (-128886577165163) false).map Grid.toRows)
private def box27686_26_gram215_left : Option (Grid 12) := box27686_26_gram215_leftRows.map Grid.ofRows
private theorem box27686_26_gram215_left_eq : splitChild? row27686Orientation.signs box27686_26_gram215_run0 0 0 1 7 (-128886577165163) false = box27686_26_gram215_left := by decide +kernel

private def box27686_26_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram215_run0 0 0 1 7 (-128886577165163) true).map Grid.toRows)
private def box27686_26_gram215_right : Option (Grid 12) := box27686_26_gram215_rightRows.map Grid.ofRows
private theorem box27686_26_gram215_right_eq : splitChild? row27686Orientation.signs box27686_26_gram215_run0 0 0 1 7 (-128886577165163) true = box27686_26_gram215_right := by decide +kernel

private def box27686_26_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram215_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b1988793b193b783987391738173a9409740b39887a38793a983987352739073a341a041403132709840974087a38493907375a1a4718471a37143717031))).map Grid.toRows)
private def box27686_26_gram216_run0 : Option (Grid 12) := box27686_26_gram216_run0Rows.map Grid.ofRows
private theorem box27686_26_gram216_run0_eq : (box27686_26_gram215_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b1988793b193b783987391738173a9409740b39887a38793a983987352739073a341a041403132709840974087a38493907375a1a4718471a37143717031)) = box27686_26_gram216_run0 := by decide +kernel

private def box27686_26_gram216_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram216_run0.bind (run row27686Orientation.signs 9 0x52b6b265b573b273b753b3a9a9b8b7a8b573))).map Grid.toRows)
private def box27686_26_gram216_run32 : Option (Grid 12) := box27686_26_gram216_run32Rows.map Grid.ofRows
private theorem box27686_26_gram216_run32_eq : (box27686_26_gram216_run0.bind (run row27686Orientation.signs 9 0x52b6b265b573b273b753b3a9a9b8b7a8b573)) = box27686_26_gram216_run32 := by decide +kernel

private theorem box27686_26_gram216_run : box27686_26_gram215_left.bind (run row27686Orientation.signs 41 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b1988793b193b783987391738173a9409740b39887a38793a983987352739073a341a041403132709840974087a38493907375a1a4718471a37143717031) = box27686_26_gram216_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b1988793b193b783987391738173a9409740b39887a38793a983987352739073a341a041403132709840974087a38493907375a1a4718471a37143717031 box27686_26_gram216_run0_eq (box27686_26_gram216_run32_eq)

def box27686_26_gram216 : Tree 12 := .close 41 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b1988793b193b783987391738173a9409740b39887a38793a983987352739073a341a041403132709840974087a38493907375a1a4718471a37143717031
private theorem box27686_26_gram216_checked : box27686_26_gram216.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram215_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram216_run (by decide +kernel)

private def box27686_26_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram215_right.bind (run row27686Orientation.signs 10 0x9840974087a3849375a1a4718471a37143717031))).map Grid.toRows)
private def box27686_26_gram217_run0 : Option (Grid 12) := box27686_26_gram217_run0Rows.map Grid.ofRows
private theorem box27686_26_gram217_run0_eq : (box27686_26_gram215_right.bind (run row27686Orientation.signs 10 0x9840974087a3849375a1a4718471a37143717031)) = box27686_26_gram217_run0 := by decide +kernel

private theorem box27686_26_gram217_run : box27686_26_gram215_right.bind (run row27686Orientation.signs 10 0x9840974087a3849375a1a4718471a37143717031) = box27686_26_gram217_run0 :=
  box27686_26_gram217_run0_eq

private def box27686_26_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram217_run0 0 0 3 7 (-9372321647120) false).map Grid.toRows)
private def box27686_26_gram217_left : Option (Grid 12) := box27686_26_gram217_leftRows.map Grid.ofRows
private theorem box27686_26_gram217_left_eq : splitChild? row27686Orientation.signs box27686_26_gram217_run0 0 0 3 7 (-9372321647120) false = box27686_26_gram217_left := by decide +kernel

private def box27686_26_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram217_run0 0 0 3 7 (-9372321647120) true).map Grid.toRows)
private def box27686_26_gram217_right : Option (Grid 12) := box27686_26_gram217_rightRows.map Grid.ofRows
private theorem box27686_26_gram217_right_eq : splitChild? row27686Orientation.signs box27686_26_gram217_run0 0 0 3 7 (-9372321647120) true = box27686_26_gram217_right := by decide +kernel

private def box27686_26_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram217_left.bind (run row27686Orientation.signs 28 0x52b6b265b573b273b781b3a9a9b8b7a8ba81a940b1988793b19398735273917381739073a041403132709740b39887a38793a98398737031))).map Grid.toRows)
private def box27686_26_gram218_run0 : Option (Grid 12) := box27686_26_gram218_run0Rows.map Grid.ofRows
private theorem box27686_26_gram218_run0_eq : (box27686_26_gram217_left.bind (run row27686Orientation.signs 28 0x52b6b265b573b273b781b3a9a9b8b7a8ba81a940b1988793b19398735273917381739073a041403132709740b39887a38793a98398737031)) = box27686_26_gram218_run0 := by decide +kernel

private theorem box27686_26_gram218_run : box27686_26_gram217_left.bind (run row27686Orientation.signs 28 0x52b6b265b573b273b781b3a9a9b8b7a8ba81a940b1988793b19398735273917381739073a041403132709740b39887a38793a98398737031) = box27686_26_gram218_run0 :=
  box27686_26_gram218_run0_eq

def box27686_26_gram218 : Tree 12 := .close 28 0x52b6b265b573b273b781b3a9a9b8b7a8ba81a940b1988793b19398735273917381739073a041403132709740b39887a38793a98398737031
private theorem box27686_26_gram218_checked : box27686_26_gram218.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram217_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram218_run (by decide +kernel)

private def box27686_26_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram217_right.bind (run row27686Orientation.signs 30 0x52b6b265b573b273b781b3a9a9b8b7a88793ba81a9409740b19887a3b193a9839873527391739073a341a041403132709740b3989873537143717031))).map Grid.toRows)
private def box27686_26_gram219_run0 : Option (Grid 12) := box27686_26_gram219_run0Rows.map Grid.ofRows
private theorem box27686_26_gram219_run0_eq : (box27686_26_gram217_right.bind (run row27686Orientation.signs 30 0x52b6b265b573b273b781b3a9a9b8b7a88793ba81a9409740b19887a3b193a9839873527391739073a341a041403132709740b3989873537143717031)) = box27686_26_gram219_run0 := by decide +kernel

private theorem box27686_26_gram219_run : box27686_26_gram217_right.bind (run row27686Orientation.signs 30 0x52b6b265b573b273b781b3a9a9b8b7a88793ba81a9409740b19887a3b193a9839873527391739073a341a041403132709740b3989873537143717031) = box27686_26_gram219_run0 :=
  box27686_26_gram219_run0_eq

def box27686_26_gram219 : Tree 12 := .close 30 0x52b6b265b573b273b781b3a9a9b8b7a88793ba81a9409740b19887a3b193a9839873527391739073a341a041403132709740b3989873537143717031
private theorem box27686_26_gram219_checked : box27686_26_gram219.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram217_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram219_run (by decide +kernel)

def box27686_26_gram217 : Tree 12 := .split 10 0x9840974087a3849375a1a4718471a37143717031 3 7 (-9372321647120) box27686_26_gram218 box27686_26_gram219
private theorem box27686_26_gram217_checked : box27686_26_gram217.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram215_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram217_run box27686_26_gram217_left_eq box27686_26_gram217_right_eq box27686_26_gram218_checked box27686_26_gram219_checked

def box27686_26_gram215 : Tree 12 := .split 9 0x84a78793987087a380a3a341a041a471a051 1 7 (-128886577165163) box27686_26_gram216 box27686_26_gram217
private theorem box27686_26_gram215_checked : box27686_26_gram215.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram214_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram215_run box27686_26_gram215_left_eq box27686_26_gram215_right_eq box27686_26_gram216_checked box27686_26_gram217_checked

private def box27686_26_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram214_right.bind (run row27686Orientation.signs 10 0x98408493847184a787a38793981080a3a341a041))).map Grid.toRows)
private def box27686_26_gram220_run0 : Option (Grid 12) := box27686_26_gram220_run0Rows.map Grid.ofRows
private theorem box27686_26_gram220_run0_eq : (box27686_26_gram214_right.bind (run row27686Orientation.signs 10 0x98408493847184a787a38793981080a3a341a041)) = box27686_26_gram220_run0 := by decide +kernel

private theorem box27686_26_gram220_run : box27686_26_gram214_right.bind (run row27686Orientation.signs 10 0x98408493847184a787a38793981080a3a341a041) = box27686_26_gram220_run0 :=
  box27686_26_gram220_run0_eq

private def box27686_26_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram220_run0 0 0 1 7 (-128886577165163) false).map Grid.toRows)
private def box27686_26_gram220_left : Option (Grid 12) := box27686_26_gram220_leftRows.map Grid.ofRows
private theorem box27686_26_gram220_left_eq : splitChild? row27686Orientation.signs box27686_26_gram220_run0 0 0 1 7 (-128886577165163) false = box27686_26_gram220_left := by decide +kernel

private def box27686_26_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram220_run0 0 0 1 7 (-128886577165163) true).map Grid.toRows)
private def box27686_26_gram220_right : Option (Grid 12) := box27686_26_gram220_rightRows.map Grid.ofRows
private theorem box27686_26_gram220_right_eq : splitChild? row27686Orientation.signs box27686_26_gram220_run0 0 0 1 7 (-128886577165163) true = box27686_26_gram220_right := by decide +kernel

private def box27686_26_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram220_left.bind (run row27686Orientation.signs 32 0x21b661a5a675b175b17475b3b793b493b573b273b753b3a9a9b8b7a8b375ba81b781a940b7a8b1988793b193ba8398739173817321739073a05150319740b39887a38793a983987390735371a34140313270974075a1a47143717031))).map Grid.toRows)
private def box27686_26_gram221_run0 : Option (Grid 12) := box27686_26_gram221_run0Rows.map Grid.ofRows
private theorem box27686_26_gram221_run0_eq : (box27686_26_gram220_left.bind (run row27686Orientation.signs 32 0x21b661a5a675b175b17475b3b793b493b573b273b753b3a9a9b8b7a8b375ba81b781a940b7a8b1988793b193ba8398739173817321739073a05150319740b39887a38793a983987390735371a34140313270974075a1a47143717031)) = box27686_26_gram221_run0 := by decide +kernel

private def box27686_26_gram221_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram221_run0.bind (run row27686Orientation.signs 14 0x21b661a5a675b175b17475b3b793b493b573b273b753b3a9a9b8b7a8))).map Grid.toRows)
private def box27686_26_gram221_run32 : Option (Grid 12) := box27686_26_gram221_run32Rows.map Grid.ofRows
private theorem box27686_26_gram221_run32_eq : (box27686_26_gram221_run0.bind (run row27686Orientation.signs 14 0x21b661a5a675b175b17475b3b793b493b573b273b753b3a9a9b8b7a8)) = box27686_26_gram221_run32 := by decide +kernel

private theorem box27686_26_gram221_run : box27686_26_gram220_left.bind (run row27686Orientation.signs 46 0x21b661a5a675b175b17475b3b793b493b573b273b753b3a9a9b8b7a8b375ba81b781a940b7a8b1988793b193ba8398739173817321739073a05150319740b39887a38793a983987390735371a34140313270974075a1a47143717031) = box27686_26_gram221_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x21b661a5a675b175b17475b3b793b493b573b273b753b3a9a9b8b7a8b375ba81b781a940b7a8b1988793b193ba8398739173817321739073a05150319740b39887a38793a983987390735371a34140313270974075a1a47143717031 box27686_26_gram221_run0_eq (box27686_26_gram221_run32_eq)

def box27686_26_gram221 : Tree 12 := .close 46 0x21b661a5a675b175b17475b3b793b493b573b273b753b3a9a9b8b7a8b375ba81b781a940b7a8b1988793b193ba8398739173817321739073a05150319740b39887a38793a983987390735371a34140313270974075a1a47143717031
private theorem box27686_26_gram221_checked : box27686_26_gram221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram220_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram221_run (by decide +kernel)

private def box27686_26_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram220_right.bind (run row27686Orientation.signs 7 0xb3989873974087a3a471a3717031))).map Grid.toRows)
private def box27686_26_gram222_run0 : Option (Grid 12) := box27686_26_gram222_run0Rows.map Grid.ofRows
private theorem box27686_26_gram222_run0_eq : (box27686_26_gram220_right.bind (run row27686Orientation.signs 7 0xb3989873974087a3a471a3717031)) = box27686_26_gram222_run0 := by decide +kernel

private theorem box27686_26_gram222_run : box27686_26_gram220_right.bind (run row27686Orientation.signs 7 0xb3989873974087a3a471a3717031) = box27686_26_gram222_run0 :=
  box27686_26_gram222_run0_eq

private def box27686_26_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram222_run0 0 0 3 7 (-9372321647120) false).map Grid.toRows)
private def box27686_26_gram222_left : Option (Grid 12) := box27686_26_gram222_leftRows.map Grid.ofRows
private theorem box27686_26_gram222_left_eq : splitChild? row27686Orientation.signs box27686_26_gram222_run0 0 0 3 7 (-9372321647120) false = box27686_26_gram222_left := by decide +kernel

private def box27686_26_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram222_run0 0 0 3 7 (-9372321647120) true).map Grid.toRows)
private def box27686_26_gram222_right : Option (Grid 12) := box27686_26_gram222_rightRows.map Grid.ofRows
private theorem box27686_26_gram222_right_eq : splitChild? row27686Orientation.signs box27686_26_gram222_run0 0 0 3 7 (-9372321647120) true = box27686_26_gram222_right := by decide +kernel

private def box27686_26_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram222_left.bind (run row27686Orientation.signs 28 0x52b6b265b573b2735273b781b3a9a9b8b7a8b19898738173ba813270a9409740b19887a375a38793b193a98398739173a0739073a3717031))).map Grid.toRows)
private def box27686_26_gram223_run0 : Option (Grid 12) := box27686_26_gram223_run0Rows.map Grid.ofRows
private theorem box27686_26_gram223_run0_eq : (box27686_26_gram222_left.bind (run row27686Orientation.signs 28 0x52b6b265b573b2735273b781b3a9a9b8b7a8b19898738173ba813270a9409740b19887a375a38793b193a98398739173a0739073a3717031)) = box27686_26_gram223_run0 := by decide +kernel

private theorem box27686_26_gram223_run : box27686_26_gram222_left.bind (run row27686Orientation.signs 28 0x52b6b265b573b2735273b781b3a9a9b8b7a8b19898738173ba813270a9409740b19887a375a38793b193a98398739173a0739073a3717031) = box27686_26_gram223_run0 :=
  box27686_26_gram223_run0_eq

def box27686_26_gram223 : Tree 12 := .close 28 0x52b6b265b573b2735273b781b3a9a9b8b7a8b19898738173ba813270a9409740b19887a375a38793b193a98398739173a0739073a3717031
private theorem box27686_26_gram223_checked : box27686_26_gram223.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram222_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram223_run (by decide +kernel)

private def box27686_26_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram222_right.bind (run row27686Orientation.signs 28 0x52b6b265b573b273b781b3a9a9b8b7a8b19887a3879352738173ba813270a9409740b19875a38793b193a98398739173a0739073a3717031))).map Grid.toRows)
private def box27686_26_gram224_run0 : Option (Grid 12) := box27686_26_gram224_run0Rows.map Grid.ofRows
private theorem box27686_26_gram224_run0_eq : (box27686_26_gram222_right.bind (run row27686Orientation.signs 28 0x52b6b265b573b273b781b3a9a9b8b7a8b19887a3879352738173ba813270a9409740b19875a38793b193a98398739173a0739073a3717031)) = box27686_26_gram224_run0 := by decide +kernel

private theorem box27686_26_gram224_run : box27686_26_gram222_right.bind (run row27686Orientation.signs 28 0x52b6b265b573b273b781b3a9a9b8b7a8b19887a3879352738173ba813270a9409740b19875a38793b193a98398739173a0739073a3717031) = box27686_26_gram224_run0 :=
  box27686_26_gram224_run0_eq

def box27686_26_gram224 : Tree 12 := .close 28 0x52b6b265b573b273b781b3a9a9b8b7a8b19887a3879352738173ba813270a9409740b19875a38793b193a98398739173a0739073a3717031
private theorem box27686_26_gram224_checked : box27686_26_gram224.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram222_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram224_run (by decide +kernel)

def box27686_26_gram222 : Tree 12 := .split 7 0xb3989873974087a3a471a3717031 3 7 (-9372321647120) box27686_26_gram223 box27686_26_gram224
private theorem box27686_26_gram222_checked : box27686_26_gram222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram220_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram222_run box27686_26_gram222_left_eq box27686_26_gram222_right_eq box27686_26_gram223_checked box27686_26_gram224_checked

def box27686_26_gram220 : Tree 12 := .split 10 0x98408493847184a787a38793981080a3a341a041 1 7 (-128886577165163) box27686_26_gram221 box27686_26_gram222
private theorem box27686_26_gram220_checked : box27686_26_gram220.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram214_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram220_run box27686_26_gram220_left_eq box27686_26_gram220_right_eq box27686_26_gram221_checked box27686_26_gram222_checked

def box27686_26_gram214 : Tree 12 := .split 6 0x907380919173974050737031 1 10 (152183712950925) box27686_26_gram215 box27686_26_gram220
private theorem box27686_26_gram214_checked : box27686_26_gram214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram206_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram214_run box27686_26_gram214_left_eq box27686_26_gram214_right_eq box27686_26_gram215_checked box27686_26_gram220_checked

def box27686_26_gram206 : Tree 12 := .split 5 0x974140319143a4714371 3 7 (-15268202445207) box27686_26_gram207 box27686_26_gram214
private theorem box27686_26_gram206_checked : box27686_26_gram206.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram194_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram206_run box27686_26_gram206_left_eq box27686_26_gram206_right_eq box27686_26_gram207_checked box27686_26_gram214_checked

def box27686_26_gram194 : Tree 12 := .split 3 0x437575a154a1 1 7 (-139544374338108) box27686_26_gram195 box27686_26_gram206
theorem box27686_26_gram194_checked : box27686_26_gram194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram170_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram194_run box27686_26_gram194_left_eq box27686_26_gram194_right_eq box27686_26_gram195_checked box27686_26_gram206_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
