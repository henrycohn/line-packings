module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram170_right.bind (run row27686Orientation.signs 3 0x437575a154a1))).map Grid.toRows)
private def box27686_27_gram196_run0 : Option (Grid 12) := box27686_27_gram196_run0Rows.map Grid.ofRows
private theorem box27686_27_gram196_run0_eq : (box27686_27_gram170_right.bind (run row27686Orientation.signs 3 0x437575a154a1)) = box27686_27_gram196_run0 := by decide +kernel

private theorem box27686_27_gram196_run : box27686_27_gram170_right.bind (run row27686Orientation.signs 3 0x437575a154a1) = box27686_27_gram196_run0 :=
  box27686_27_gram196_run0_eq

private def box27686_27_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram196_run0 0 0 1 7 (-139537192592443) false).map Grid.toRows)
private def box27686_27_gram196_left : Option (Grid 12) := box27686_27_gram196_leftRows.map Grid.ofRows
private theorem box27686_27_gram196_left_eq : splitChild? row27686Orientation.signs box27686_27_gram196_run0 0 0 1 7 (-139537192592443) false = box27686_27_gram196_left := by decide +kernel

private def box27686_27_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram196_run0 0 0 1 7 (-139537192592443) true).map Grid.toRows)
private def box27686_27_gram196_right : Option (Grid 12) := box27686_27_gram196_rightRows.map Grid.ofRows
private theorem box27686_27_gram196_right_eq : splitChild? row27686Orientation.signs box27686_27_gram196_run0 0 0 1 7 (-139537192592443) true = box27686_27_gram196_right := by decide +kernel

private def box27686_27_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram196_left.bind (run row27686Orientation.signs 10 0x974080a3a341a04140319574a471437197417031))).map Grid.toRows)
private def box27686_27_gram197_run0 : Option (Grid 12) := box27686_27_gram197_run0Rows.map Grid.ofRows
private theorem box27686_27_gram197_run0_eq : (box27686_27_gram196_left.bind (run row27686Orientation.signs 10 0x974080a3a341a04140319574a471437197417031)) = box27686_27_gram197_run0 := by decide +kernel

private theorem box27686_27_gram197_run : box27686_27_gram196_left.bind (run row27686Orientation.signs 10 0x974080a3a341a04140319574a471437197417031) = box27686_27_gram197_run0 :=
  box27686_27_gram197_run0_eq

private def box27686_27_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram197_run0 0 0 3 7 (-14799633971490) false).map Grid.toRows)
private def box27686_27_gram197_left : Option (Grid 12) := box27686_27_gram197_leftRows.map Grid.ofRows
private theorem box27686_27_gram197_left_eq : splitChild? row27686Orientation.signs box27686_27_gram197_run0 0 0 3 7 (-14799633971490) false = box27686_27_gram197_left := by decide +kernel

private def box27686_27_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram197_run0 0 0 3 7 (-14799633971490) true).map Grid.toRows)
private def box27686_27_gram197_right : Option (Grid 12) := box27686_27_gram197_rightRows.map Grid.ofRows
private theorem box27686_27_gram197_right_eq : splitChild? row27686Orientation.signs box27686_27_gram197_run0 0 0 3 7 (-14799633971490) true = box27686_27_gram197_right := by decide +kernel

private def box27686_27_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram197_left.bind (run row27686Orientation.signs 18 0x98708793917380739870974080a38793a04140319870974087a390738073507343717031))).map Grid.toRows)
private def box27686_27_gram198_run0 : Option (Grid 12) := box27686_27_gram198_run0Rows.map Grid.ofRows
private theorem box27686_27_gram198_run0_eq : (box27686_27_gram197_left.bind (run row27686Orientation.signs 18 0x98708793917380739870974080a38793a04140319870974087a390738073507343717031)) = box27686_27_gram198_run0 := by decide +kernel

private theorem box27686_27_gram198_run : box27686_27_gram197_left.bind (run row27686Orientation.signs 18 0x98708793917380739870974080a38793a04140319870974087a390738073507343717031) = box27686_27_gram198_run0 :=
  box27686_27_gram198_run0_eq

private def box27686_27_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram198_run0 0 0 1 10 (152481891742644) false).map Grid.toRows)
private def box27686_27_gram198_left : Option (Grid 12) := box27686_27_gram198_leftRows.map Grid.ofRows
private theorem box27686_27_gram198_left_eq : splitChild? row27686Orientation.signs box27686_27_gram198_run0 0 0 1 10 (152481891742644) false = box27686_27_gram198_left := by decide +kernel

private def box27686_27_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram198_run0 0 0 1 10 (152481891742644) true).map Grid.toRows)
private def box27686_27_gram198_right : Option (Grid 12) := box27686_27_gram198_rightRows.map Grid.ofRows
private theorem box27686_27_gram198_right_eq : splitChild? row27686Orientation.signs box27686_27_gram198_run0 0 0 1 10 (152481891742644) true = box27686_27_gram198_right := by decide +kernel

private def box27686_27_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram198_left.bind (run row27686Orientation.signs 7 0xb398987387a3a341a041a471a051))).map Grid.toRows)
private def box27686_27_gram199_run0 : Option (Grid 12) := box27686_27_gram199_run0Rows.map Grid.ofRows
private theorem box27686_27_gram199_run0_eq : (box27686_27_gram198_left.bind (run row27686Orientation.signs 7 0xb398987387a3a341a041a471a051)) = box27686_27_gram199_run0 := by decide +kernel

private theorem box27686_27_gram199_run : box27686_27_gram198_left.bind (run row27686Orientation.signs 7 0xb398987387a3a341a041a471a051) = box27686_27_gram199_run0 :=
  box27686_27_gram199_run0_eq

private def box27686_27_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram199_run0 0 0 1 7 (-150008271245220) false).map Grid.toRows)
private def box27686_27_gram199_left : Option (Grid 12) := box27686_27_gram199_leftRows.map Grid.ofRows
private theorem box27686_27_gram199_left_eq : splitChild? row27686Orientation.signs box27686_27_gram199_run0 0 0 1 7 (-150008271245220) false = box27686_27_gram199_left := by decide +kernel

private def box27686_27_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram199_run0 0 0 1 7 (-150008271245220) true).map Grid.toRows)
private def box27686_27_gram199_right : Option (Grid 12) := box27686_27_gram199_rightRows.map Grid.ofRows
private theorem box27686_27_gram199_right_eq : splitChild? row27686Orientation.signs box27686_27_gram199_run0 0 0 1 7 (-150008271245220) true = box27686_27_gram199_right := by decide +kernel

private def box27686_27_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram199_left.bind (run row27686Orientation.signs 17 0xa9b8ba81a940b198b1939873917381734031974087a3a9839073a471a37143717031))).map Grid.toRows)
private def box27686_27_gram200_run0 : Option (Grid 12) := box27686_27_gram200_run0Rows.map Grid.ofRows
private theorem box27686_27_gram200_run0_eq : (box27686_27_gram199_left.bind (run row27686Orientation.signs 17 0xa9b8ba81a940b198b1939873917381734031974087a3a9839073a471a37143717031)) = box27686_27_gram200_run0 := by decide +kernel

private theorem box27686_27_gram200_run : box27686_27_gram199_left.bind (run row27686Orientation.signs 17 0xa9b8ba81a940b198b1939873917381734031974087a3a9839073a471a37143717031) = box27686_27_gram200_run0 :=
  box27686_27_gram200_run0_eq

def box27686_27_gram200 : Tree 12 := .close 17 0xa9b8ba81a940b198b1939873917381734031974087a3a9839073a471a37143717031
private theorem box27686_27_gram200_checked : box27686_27_gram200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram199_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram200_run (by decide +kernel)

private def box27686_27_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram199_right.bind (run row27686Orientation.signs 32 0x40b5b475b07550a4a09475b3b783b483b573b073b75354a1b78173415031a4904310b3a940a9a9b8b7a8b1988793b0839873917381739073ba815371a041a9409740b19887a38493b193a98391738173907375a1a471a37143717031))).map Grid.toRows)
private def box27686_27_gram201_run0 : Option (Grid 12) := box27686_27_gram201_run0Rows.map Grid.ofRows
private theorem box27686_27_gram201_run0_eq : (box27686_27_gram199_right.bind (run row27686Orientation.signs 32 0x40b5b475b07550a4a09475b3b783b483b573b073b75354a1b78173415031a4904310b3a940a9a9b8b7a8b1988793b0839873917381739073ba815371a041a9409740b19887a38493b193a98391738173907375a1a471a37143717031)) = box27686_27_gram201_run0 := by decide +kernel

private def box27686_27_gram201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram201_run0.bind (run row27686Orientation.signs 14 0x40b5b475b07550a4a09475b3b783b483b573b073b75354a1b7817341))).map Grid.toRows)
private def box27686_27_gram201_run32 : Option (Grid 12) := box27686_27_gram201_run32Rows.map Grid.ofRows
private theorem box27686_27_gram201_run32_eq : (box27686_27_gram201_run0.bind (run row27686Orientation.signs 14 0x40b5b475b07550a4a09475b3b783b483b573b073b75354a1b7817341)) = box27686_27_gram201_run32 := by decide +kernel

private theorem box27686_27_gram201_run : box27686_27_gram199_right.bind (run row27686Orientation.signs 46 0x40b5b475b07550a4a09475b3b783b483b573b073b75354a1b78173415031a4904310b3a940a9a9b8b7a8b1988793b0839873917381739073ba815371a041a9409740b19887a38493b193a98391738173907375a1a471a37143717031) = box27686_27_gram201_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x40b5b475b07550a4a09475b3b783b483b573b073b75354a1b78173415031a4904310b3a940a9a9b8b7a8b1988793b0839873917381739073ba815371a041a9409740b19887a38493b193a98391738173907375a1a471a37143717031 box27686_27_gram201_run0_eq (box27686_27_gram201_run32_eq)

def box27686_27_gram201 : Tree 12 := .close 46 0x40b5b475b07550a4a09475b3b783b483b573b073b75354a1b78173415031a4904310b3a940a9a9b8b7a8b1988793b0839873917381739073ba815371a041a9409740b19887a38493b193a98391738173907375a1a471a37143717031
private theorem box27686_27_gram201_checked : box27686_27_gram201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram199_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram201_run (by decide +kernel)

def box27686_27_gram199 : Tree 12 := .split 7 0xb398987387a3a341a041a471a051 1 7 (-150008271245220) box27686_27_gram200 box27686_27_gram201
private theorem box27686_27_gram199_checked : box27686_27_gram199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram198_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram199_run box27686_27_gram199_left_eq box27686_27_gram199_right_eq box27686_27_gram200_checked box27686_27_gram201_checked

private def box27686_27_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram198_right.bind (run row27686Orientation.signs 23 0x71a9a9b8ba98917497a3a973a341a490a9b8ba81b198b19398738173b39887a39873a34187a3a471a051a341a041))).map Grid.toRows)
private def box27686_27_gram202_run0 : Option (Grid 12) := box27686_27_gram202_run0Rows.map Grid.ofRows
private theorem box27686_27_gram202_run0_eq : (box27686_27_gram198_right.bind (run row27686Orientation.signs 23 0x71a9a9b8ba98917497a3a973a341a490a9b8ba81b198b19398738173b39887a39873a34187a3a471a051a341a041)) = box27686_27_gram202_run0 := by decide +kernel

private theorem box27686_27_gram202_run : box27686_27_gram198_right.bind (run row27686Orientation.signs 23 0x71a9a9b8ba98917497a3a973a341a490a9b8ba81b198b19398738173b39887a39873a34187a3a471a051a341a041) = box27686_27_gram202_run0 :=
  box27686_27_gram202_run0_eq

def box27686_27_gram202 : Tree 12 := .close 23 0x71a9a9b8ba98917497a3a973a341a490a9b8ba81b198b19398738173b39887a39873a34187a3a471a051a341a041
private theorem box27686_27_gram202_checked : box27686_27_gram202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram198_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram202_run (by decide +kernel)

def box27686_27_gram198 : Tree 12 := .split 18 0x98708793917380739870974080a38793a04140319870974087a390738073507343717031 1 10 (152481891742644) box27686_27_gram199 box27686_27_gram202
private theorem box27686_27_gram198_checked : box27686_27_gram198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram197_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram198_run box27686_27_gram198_left_eq box27686_27_gram198_right_eq box27686_27_gram199_checked box27686_27_gram202_checked

private def box27686_27_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram197_right.bind (run row27686Orientation.signs 10 0x87939870917390738073974087a3907350737031))).map Grid.toRows)
private def box27686_27_gram203_run0 : Option (Grid 12) := box27686_27_gram203_run0Rows.map Grid.ofRows
private theorem box27686_27_gram203_run0_eq : (box27686_27_gram197_right.bind (run row27686Orientation.signs 10 0x87939870917390738073974087a3907350737031)) = box27686_27_gram203_run0 := by decide +kernel

private theorem box27686_27_gram203_run : box27686_27_gram197_right.bind (run row27686Orientation.signs 10 0x87939870917390738073974087a3907350737031) = box27686_27_gram203_run0 :=
  box27686_27_gram203_run0_eq

private def box27686_27_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram203_run0 0 0 1 10 (152481891742644) false).map Grid.toRows)
private def box27686_27_gram203_left : Option (Grid 12) := box27686_27_gram203_leftRows.map Grid.ofRows
private theorem box27686_27_gram203_left_eq : splitChild? row27686Orientation.signs box27686_27_gram203_run0 0 0 1 10 (152481891742644) false = box27686_27_gram203_left := by decide +kernel

private def box27686_27_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram203_run0 0 0 1 10 (152481891742644) true).map Grid.toRows)
private def box27686_27_gram203_right : Option (Grid 12) := box27686_27_gram203_rightRows.map Grid.ofRows
private theorem box27686_27_gram203_right_eq : splitChild? row27686Orientation.signs box27686_27_gram203_run0 0 0 1 10 (152481891742644) true = box27686_27_gram203_right := by decide +kernel

private def box27686_27_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram203_left.bind (run row27686Orientation.signs 6 0xb398987387a3a341a471a051))).map Grid.toRows)
private def box27686_27_gram204_run0 : Option (Grid 12) := box27686_27_gram204_run0Rows.map Grid.ofRows
private theorem box27686_27_gram204_run0_eq : (box27686_27_gram203_left.bind (run row27686Orientation.signs 6 0xb398987387a3a341a471a051)) = box27686_27_gram204_run0 := by decide +kernel

private theorem box27686_27_gram204_run : box27686_27_gram203_left.bind (run row27686Orientation.signs 6 0xb398987387a3a341a471a051) = box27686_27_gram204_run0 :=
  box27686_27_gram204_run0_eq

private def box27686_27_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram204_run0 0 0 1 7 (-150008271245220) false).map Grid.toRows)
private def box27686_27_gram204_left : Option (Grid 12) := box27686_27_gram204_leftRows.map Grid.ofRows
private theorem box27686_27_gram204_left_eq : splitChild? row27686Orientation.signs box27686_27_gram204_run0 0 0 1 7 (-150008271245220) false = box27686_27_gram204_left := by decide +kernel

private def box27686_27_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram204_run0 0 0 1 7 (-150008271245220) true).map Grid.toRows)
private def box27686_27_gram204_right : Option (Grid 12) := box27686_27_gram204_rightRows.map Grid.ofRows
private theorem box27686_27_gram204_right_eq : splitChild? row27686Orientation.signs box27686_27_gram204_run0 0 0 1 7 (-150008271245220) true = box27686_27_gram204_right := by decide +kernel

private def box27686_27_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram204_left.bind (run row27686Orientation.signs 18 0xa9b89873ba81a9409740b198b1938193a98398739173907340319740a073a47143717031))).map Grid.toRows)
private def box27686_27_gram205_run0 : Option (Grid 12) := box27686_27_gram205_run0Rows.map Grid.ofRows
private theorem box27686_27_gram205_run0_eq : (box27686_27_gram204_left.bind (run row27686Orientation.signs 18 0xa9b89873ba81a9409740b198b1938193a98398739173907340319740a073a47143717031)) = box27686_27_gram205_run0 := by decide +kernel

private theorem box27686_27_gram205_run : box27686_27_gram204_left.bind (run row27686Orientation.signs 18 0xa9b89873ba81a9409740b198b1938193a98398739173907340319740a073a47143717031) = box27686_27_gram205_run0 :=
  box27686_27_gram205_run0_eq

def box27686_27_gram205 : Tree 12 := .close 18 0xa9b89873ba81a9409740b198b1938193a98398739173907340319740a073a47143717031
private theorem box27686_27_gram205_checked : box27686_27_gram205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram204_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram205_run (by decide +kernel)

private def box27686_27_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram204_right.bind (run row27686Orientation.signs 20 0x40a9a9b89873ba81a9409740b198b193a983987391738173a0414031974087a3a471a37143717031))).map Grid.toRows)
private def box27686_27_gram206_run0 : Option (Grid 12) := box27686_27_gram206_run0Rows.map Grid.ofRows
private theorem box27686_27_gram206_run0_eq : (box27686_27_gram204_right.bind (run row27686Orientation.signs 20 0x40a9a9b89873ba81a9409740b198b193a983987391738173a0414031974087a3a471a37143717031)) = box27686_27_gram206_run0 := by decide +kernel

private theorem box27686_27_gram206_run : box27686_27_gram204_right.bind (run row27686Orientation.signs 20 0x40a9a9b89873ba81a9409740b198b193a983987391738173a0414031974087a3a471a37143717031) = box27686_27_gram206_run0 :=
  box27686_27_gram206_run0_eq

def box27686_27_gram206 : Tree 12 := .close 20 0x40a9a9b89873ba81a9409740b198b193a983987391738173a0414031974087a3a471a37143717031
private theorem box27686_27_gram206_checked : box27686_27_gram206.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram204_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram206_run (by decide +kernel)

def box27686_27_gram204 : Tree 12 := .split 6 0xb398987387a3a341a471a051 1 7 (-150008271245220) box27686_27_gram205 box27686_27_gram206
private theorem box27686_27_gram204_checked : box27686_27_gram204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram203_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram204_run box27686_27_gram204_left_eq box27686_27_gram204_right_eq box27686_27_gram205_checked box27686_27_gram206_checked

private def box27686_27_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram203_right.bind (run row27686Orientation.signs 32 0x9081803181b9b1a5917497a38193b5739173a34197a0a490b3a9a9b8b7a8ba81b781b198b19381939873b39891a587a398738073a351a94087a3a98395735371a341a04175a1a471a051))).map Grid.toRows)
private def box27686_27_gram207_run0 : Option (Grid 12) := box27686_27_gram207_run0Rows.map Grid.ofRows
private theorem box27686_27_gram207_run0_eq : (box27686_27_gram203_right.bind (run row27686Orientation.signs 32 0x9081803181b9b1a5917497a38193b5739173a34197a0a490b3a9a9b8b7a8ba81b781b198b19381939873b39891a587a398738073a351a94087a3a98395735371a341a04175a1a471a051)) = box27686_27_gram207_run0 := by decide +kernel

private def box27686_27_gram207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram207_run0.bind (run row27686Orientation.signs 5 0x9081803181b9b1a59174))).map Grid.toRows)
private def box27686_27_gram207_run32 : Option (Grid 12) := box27686_27_gram207_run32Rows.map Grid.ofRows
private theorem box27686_27_gram207_run32_eq : (box27686_27_gram207_run0.bind (run row27686Orientation.signs 5 0x9081803181b9b1a59174)) = box27686_27_gram207_run32 := by decide +kernel

private theorem box27686_27_gram207_run : box27686_27_gram203_right.bind (run row27686Orientation.signs 37 0x9081803181b9b1a5917497a38193b5739173a34197a0a490b3a9a9b8b7a8ba81b781b198b19381939873b39891a587a398738073a351a94087a3a98395735371a341a04175a1a471a051) = box27686_27_gram207_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x9081803181b9b1a5917497a38193b5739173a34197a0a490b3a9a9b8b7a8ba81b781b198b19381939873b39891a587a398738073a351a94087a3a98395735371a341a04175a1a471a051 box27686_27_gram207_run0_eq (box27686_27_gram207_run32_eq)

def box27686_27_gram207 : Tree 12 := .close 37 0x9081803181b9b1a5917497a38193b5739173a34197a0a490b3a9a9b8b7a8ba81b781b198b19381939873b39891a587a398738073a351a94087a3a98395735371a341a04175a1a471a051
private theorem box27686_27_gram207_checked : box27686_27_gram207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram203_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram207_run (by decide +kernel)

def box27686_27_gram203 : Tree 12 := .split 10 0x87939870917390738073974087a3907350737031 1 10 (152481891742644) box27686_27_gram204 box27686_27_gram207
private theorem box27686_27_gram203_checked : box27686_27_gram203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram197_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram203_run box27686_27_gram203_left_eq box27686_27_gram203_right_eq box27686_27_gram204_checked box27686_27_gram207_checked

def box27686_27_gram197 : Tree 12 := .split 10 0x974080a3a341a04140319574a471437197417031 3 7 (-14799633971490) box27686_27_gram198 box27686_27_gram203
private theorem box27686_27_gram197_checked : box27686_27_gram197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram196_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram197_run box27686_27_gram197_left_eq box27686_27_gram197_right_eq box27686_27_gram198_checked box27686_27_gram203_checked

private def box27686_27_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram196_right.bind (run row27686Orientation.signs 5 0x974140319143a4714371))).map Grid.toRows)
private def box27686_27_gram208_run0 : Option (Grid 12) := box27686_27_gram208_run0Rows.map Grid.ofRows
private theorem box27686_27_gram208_run0_eq : (box27686_27_gram196_right.bind (run row27686Orientation.signs 5 0x974140319143a4714371)) = box27686_27_gram208_run0 := by decide +kernel

private theorem box27686_27_gram208_run : box27686_27_gram196_right.bind (run row27686Orientation.signs 5 0x974140319143a4714371) = box27686_27_gram208_run0 :=
  box27686_27_gram208_run0_eq

private def box27686_27_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram208_run0 0 0 3 7 (-14799633971490) false).map Grid.toRows)
private def box27686_27_gram208_left : Option (Grid 12) := box27686_27_gram208_leftRows.map Grid.ofRows
private theorem box27686_27_gram208_left_eq : splitChild? row27686Orientation.signs box27686_27_gram208_run0 0 0 3 7 (-14799633971490) false = box27686_27_gram208_left := by decide +kernel

private def box27686_27_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram208_run0 0 0 3 7 (-14799633971490) true).map Grid.toRows)
private def box27686_27_gram208_right : Option (Grid 12) := box27686_27_gram208_rightRows.map Grid.ofRows
private theorem box27686_27_gram208_right_eq : splitChild? row27686Orientation.signs box27686_27_gram208_run0 0 0 3 7 (-14799633971490) true = box27686_27_gram208_right := by decide +kernel

private def box27686_27_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram208_left.bind (run row27686Orientation.signs 14 0x847184a78793987197409140917350734031974087a3a37143717031))).map Grid.toRows)
private def box27686_27_gram209_run0 : Option (Grid 12) := box27686_27_gram209_run0Rows.map Grid.ofRows
private theorem box27686_27_gram209_run0_eq : (box27686_27_gram208_left.bind (run row27686Orientation.signs 14 0x847184a78793987197409140917350734031974087a3a37143717031)) = box27686_27_gram209_run0 := by decide +kernel

private theorem box27686_27_gram209_run : box27686_27_gram208_left.bind (run row27686Orientation.signs 14 0x847184a78793987197409140917350734031974087a3a37143717031) = box27686_27_gram209_run0 :=
  box27686_27_gram209_run0_eq

private def box27686_27_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram209_run0 0 0 1 10 (152481891742644) false).map Grid.toRows)
private def box27686_27_gram209_left : Option (Grid 12) := box27686_27_gram209_leftRows.map Grid.ofRows
private theorem box27686_27_gram209_left_eq : splitChild? row27686Orientation.signs box27686_27_gram209_run0 0 0 1 10 (152481891742644) false = box27686_27_gram209_left := by decide +kernel

private def box27686_27_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram209_run0 0 0 1 10 (152481891742644) true).map Grid.toRows)
private def box27686_27_gram209_right : Option (Grid 12) := box27686_27_gram209_rightRows.map Grid.ofRows
private theorem box27686_27_gram209_right_eq : splitChild? row27686Orientation.signs box27686_27_gram209_run0 0 0 1 10 (152481891742644) true = box27686_27_gram209_right := by decide +kernel

private def box27686_27_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram209_left.bind (run row27686Orientation.signs 13 0x984080a3849380738471a041984087a380a38493a471a051a341))).map Grid.toRows)
private def box27686_27_gram210_run0 : Option (Grid 12) := box27686_27_gram210_run0Rows.map Grid.ofRows
private theorem box27686_27_gram210_run0_eq : (box27686_27_gram209_left.bind (run row27686Orientation.signs 13 0x984080a3849380738471a041984087a380a38493a471a051a341)) = box27686_27_gram210_run0 := by decide +kernel

private theorem box27686_27_gram210_run : box27686_27_gram209_left.bind (run row27686Orientation.signs 13 0x984080a3849380738471a041984087a380a38493a471a051a341) = box27686_27_gram210_run0 :=
  box27686_27_gram210_run0_eq

private def box27686_27_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram210_run0 0 0 1 7 (-129066113939666) false).map Grid.toRows)
private def box27686_27_gram210_left : Option (Grid 12) := box27686_27_gram210_leftRows.map Grid.ofRows
private theorem box27686_27_gram210_left_eq : splitChild? row27686Orientation.signs box27686_27_gram210_run0 0 0 1 7 (-129066113939666) false = box27686_27_gram210_left := by decide +kernel

private def box27686_27_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram210_run0 0 0 1 7 (-129066113939666) true).map Grid.toRows)
private def box27686_27_gram210_right : Option (Grid 12) := box27686_27_gram210_rightRows.map Grid.ofRows
private theorem box27686_27_gram210_right_eq : splitChild? row27686Orientation.signs box27686_27_gram210_run0 0 0 1 7 (-129066113939666) true = box27686_27_gram210_right := by decide +kernel

private def box27686_27_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram210_left.bind (run row27686Orientation.signs 31 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81a940b198b193b783917381739073b398879398735273a0413270974087a3a983907375a1a471a3717031))).map Grid.toRows)
private def box27686_27_gram211_run0 : Option (Grid 12) := box27686_27_gram211_run0Rows.map Grid.ofRows
private theorem box27686_27_gram211_run0_eq : (box27686_27_gram210_left.bind (run row27686Orientation.signs 31 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81a940b198b193b783917381739073b398879398735273a0413270974087a3a983907375a1a471a3717031)) = box27686_27_gram211_run0 := by decide +kernel

private theorem box27686_27_gram211_run : box27686_27_gram210_left.bind (run row27686Orientation.signs 31 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81a940b198b193b783917381739073b398879398735273a0413270974087a3a983907375a1a471a3717031) = box27686_27_gram211_run0 :=
  box27686_27_gram211_run0_eq

def box27686_27_gram211 : Tree 12 := .close 31 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81a940b198b193b783917381739073b398879398735273a0413270974087a3a983907375a1a471a3717031
private theorem box27686_27_gram211_checked : box27686_27_gram211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram210_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram211_run (by decide +kernel)

private def box27686_27_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram210_right.bind (run row27686Orientation.signs 32 0xb793b753b731b3a9a9b8a3b8ba98b1a5b375ba93b793b573b732a940b375b26590a3b783b573b781b3a9a9b8b7a8ba81b1988793b193987391738173a9409740b3988793a983987352735371a04140313270974087a3a073907375a1a471a37143717031))).map Grid.toRows)
private def box27686_27_gram212_run0 : Option (Grid 12) := box27686_27_gram212_run0Rows.map Grid.ofRows
private theorem box27686_27_gram212_run0_eq : (box27686_27_gram210_right.bind (run row27686Orientation.signs 32 0xb793b753b731b3a9a9b8a3b8ba98b1a5b375ba93b793b573b732a940b375b26590a3b783b573b781b3a9a9b8b7a8ba81b1988793b193987391738173a9409740b3988793a983987352735371a04140313270974087a3a073907375a1a471a37143717031)) = box27686_27_gram212_run0 := by decide +kernel

private def box27686_27_gram212_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram212_run0.bind (run row27686Orientation.signs 18 0xb793b753b731b3a9a9b8a3b8ba98b1a5b375ba93b793b573b732a940b375b26590a3b783))).map Grid.toRows)
private def box27686_27_gram212_run32 : Option (Grid 12) := box27686_27_gram212_run32Rows.map Grid.ofRows
private theorem box27686_27_gram212_run32_eq : (box27686_27_gram212_run0.bind (run row27686Orientation.signs 18 0xb793b753b731b3a9a9b8a3b8ba98b1a5b375ba93b793b573b732a940b375b26590a3b783)) = box27686_27_gram212_run32 := by decide +kernel

private theorem box27686_27_gram212_run : box27686_27_gram210_right.bind (run row27686Orientation.signs 50 0xb793b753b731b3a9a9b8a3b8ba98b1a5b375ba93b793b573b732a940b375b26590a3b783b573b781b3a9a9b8b7a8ba81b1988793b193987391738173a9409740b3988793a983987352735371a04140313270974087a3a073907375a1a471a37143717031) = box27686_27_gram212_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0xb793b753b731b3a9a9b8a3b8ba98b1a5b375ba93b793b573b732a940b375b26590a3b783b573b781b3a9a9b8b7a8ba81b1988793b193987391738173a9409740b3988793a983987352735371a04140313270974087a3a073907375a1a471a37143717031 box27686_27_gram212_run0_eq (box27686_27_gram212_run32_eq)

def box27686_27_gram212 : Tree 12 := .close 50 0xb793b753b731b3a9a9b8a3b8ba98b1a5b375ba93b793b573b732a940b375b26590a3b783b573b781b3a9a9b8b7a8ba81b1988793b193987391738173a9409740b3988793a983987352735371a04140313270974087a3a073907375a1a471a37143717031
private theorem box27686_27_gram212_checked : box27686_27_gram212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram210_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram212_run (by decide +kernel)

def box27686_27_gram210 : Tree 12 := .split 13 0x984080a3849380738471a041984087a380a38493a471a051a341 1 7 (-129066113939666) box27686_27_gram211 box27686_27_gram212
private theorem box27686_27_gram210_checked : box27686_27_gram210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram209_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram210_run box27686_27_gram210_left_eq box27686_27_gram210_right_eq box27686_27_gram211_checked box27686_27_gram212_checked

private def box27686_27_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram209_right.bind (run row27686Orientation.signs 13 0xb193b398987387a38793a341984080a384938073a471a051a041))).map Grid.toRows)
private def box27686_27_gram213_run0 : Option (Grid 12) := box27686_27_gram213_run0Rows.map Grid.ofRows
private theorem box27686_27_gram213_run0_eq : (box27686_27_gram209_right.bind (run row27686Orientation.signs 13 0xb193b398987387a38793a341984080a384938073a471a051a041)) = box27686_27_gram213_run0 := by decide +kernel

private theorem box27686_27_gram213_run : box27686_27_gram209_right.bind (run row27686Orientation.signs 13 0xb193b398987387a38793a341984080a384938073a471a051a041) = box27686_27_gram213_run0 :=
  box27686_27_gram213_run0_eq

private def box27686_27_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram213_run0 0 0 1 7 (-129066113939666) false).map Grid.toRows)
private def box27686_27_gram213_left : Option (Grid 12) := box27686_27_gram213_leftRows.map Grid.ofRows
private theorem box27686_27_gram213_left_eq : splitChild? row27686Orientation.signs box27686_27_gram213_run0 0 0 1 7 (-129066113939666) false = box27686_27_gram213_left := by decide +kernel

private def box27686_27_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram213_run0 0 0 1 7 (-129066113939666) true).map Grid.toRows)
private def box27686_27_gram213_right : Option (Grid 12) := box27686_27_gram213_rightRows.map Grid.ofRows
private theorem box27686_27_gram213_right_eq : splitChild? row27686Orientation.signs box27686_27_gram213_run0 0 0 1 7 (-129066113939666) true = box27686_27_gram213_right := by decide +kernel

private def box27686_27_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram213_left.bind (run row27686Orientation.signs 32 0xb75475b3b793b493b573b75354a1a490b3a9a9b8b7a8ba98b375b7a39873b573ba81b781a9409740b7a8b398b19875a387939873917381739073ba815371a0414031974087a3a983907375a1a471a37143717031))).map Grid.toRows)
private def box27686_27_gram214_run0 : Option (Grid 12) := box27686_27_gram214_run0Rows.map Grid.ofRows
private theorem box27686_27_gram214_run0_eq : (box27686_27_gram213_left.bind (run row27686Orientation.signs 32 0xb75475b3b793b493b573b75354a1a490b3a9a9b8b7a8ba98b375b7a39873b573ba81b781a9409740b7a8b398b19875a387939873917381739073ba815371a0414031974087a3a983907375a1a471a37143717031)) = box27686_27_gram214_run0 := by decide +kernel

private def box27686_27_gram214_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram214_run0.bind (run row27686Orientation.signs 10 0xb75475b3b793b493b573b75354a1a490b3a9a9b8))).map Grid.toRows)
private def box27686_27_gram214_run32 : Option (Grid 12) := box27686_27_gram214_run32Rows.map Grid.ofRows
private theorem box27686_27_gram214_run32_eq : (box27686_27_gram214_run0.bind (run row27686Orientation.signs 10 0xb75475b3b793b493b573b75354a1a490b3a9a9b8)) = box27686_27_gram214_run32 := by decide +kernel

private theorem box27686_27_gram214_run : box27686_27_gram213_left.bind (run row27686Orientation.signs 42 0xb75475b3b793b493b573b75354a1a490b3a9a9b8b7a8ba98b375b7a39873b573ba81b781a9409740b7a8b398b19875a387939873917381739073ba815371a0414031974087a3a983907375a1a471a37143717031) = box27686_27_gram214_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xb75475b3b793b493b573b75354a1a490b3a9a9b8b7a8ba98b375b7a39873b573ba81b781a9409740b7a8b398b19875a387939873917381739073ba815371a0414031974087a3a983907375a1a471a37143717031 box27686_27_gram214_run0_eq (box27686_27_gram214_run32_eq)

def box27686_27_gram214 : Tree 12 := .close 42 0xb75475b3b793b493b573b75354a1a490b3a9a9b8b7a8ba98b375b7a39873b573ba81b781a9409740b7a8b398b19875a387939873917381739073ba815371a0414031974087a3a983907375a1a471a37143717031
private theorem box27686_27_gram214_checked : box27686_27_gram214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram213_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram214_run (by decide +kernel)

private def box27686_27_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram213_right.bind (run row27686Orientation.signs 32 0xb7535372b791914052b6b1a5b265917497a390a3b793b783b573b2735273b3a9a9b8b7a8b375b7a387939873b573ba81b7815371a9409740b7a8b398b19875a390a38793987391738173ba815371a04140313270a940974087a3b193a98391738173a073907375a1a471a37143717031))).map Grid.toRows)
private def box27686_27_gram215_run0 : Option (Grid 12) := box27686_27_gram215_run0Rows.map Grid.ofRows
private theorem box27686_27_gram215_run0_eq : (box27686_27_gram213_right.bind (run row27686Orientation.signs 32 0xb7535372b791914052b6b1a5b265917497a390a3b793b783b573b2735273b3a9a9b8b7a8b375b7a387939873b573ba81b7815371a9409740b7a8b398b19875a390a38793987391738173ba815371a04140313270a940974087a3b193a98391738173a073907375a1a471a37143717031)) = box27686_27_gram215_run0 := by decide +kernel

private def box27686_27_gram215_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram215_run0.bind (run row27686Orientation.signs 24 0xb7535372b791914052b6b1a5b265917497a390a3b793b783b573b2735273b3a9a9b8b7a8b375b7a387939873b573ba81))).map Grid.toRows)
private def box27686_27_gram215_run32 : Option (Grid 12) := box27686_27_gram215_run32Rows.map Grid.ofRows
private theorem box27686_27_gram215_run32_eq : (box27686_27_gram215_run0.bind (run row27686Orientation.signs 24 0xb7535372b791914052b6b1a5b265917497a390a3b793b783b573b2735273b3a9a9b8b7a8b375b7a387939873b573ba81)) = box27686_27_gram215_run32 := by decide +kernel

private theorem box27686_27_gram215_run : box27686_27_gram213_right.bind (run row27686Orientation.signs 56 0xb7535372b791914052b6b1a5b265917497a390a3b793b783b573b2735273b3a9a9b8b7a8b375b7a387939873b573ba81b7815371a9409740b7a8b398b19875a390a38793987391738173ba815371a04140313270a940974087a3b193a98391738173a073907375a1a471a37143717031) = box27686_27_gram215_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0xb7535372b791914052b6b1a5b265917497a390a3b793b783b573b2735273b3a9a9b8b7a8b375b7a387939873b573ba81b7815371a9409740b7a8b398b19875a390a38793987391738173ba815371a04140313270a940974087a3b193a98391738173a073907375a1a471a37143717031 box27686_27_gram215_run0_eq (box27686_27_gram215_run32_eq)

def box27686_27_gram215 : Tree 12 := .close 56 0xb7535372b791914052b6b1a5b265917497a390a3b793b783b573b2735273b3a9a9b8b7a8b375b7a387939873b573ba81b7815371a9409740b7a8b398b19875a390a38793987391738173ba815371a04140313270a940974087a3b193a98391738173a073907375a1a471a37143717031
private theorem box27686_27_gram215_checked : box27686_27_gram215.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram213_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram215_run (by decide +kernel)

def box27686_27_gram213 : Tree 12 := .split 13 0xb193b398987387a38793a341984080a384938073a471a051a041 1 7 (-129066113939666) box27686_27_gram214 box27686_27_gram215
private theorem box27686_27_gram213_checked : box27686_27_gram213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram209_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram213_run box27686_27_gram213_left_eq box27686_27_gram213_right_eq box27686_27_gram214_checked box27686_27_gram215_checked

def box27686_27_gram209 : Tree 12 := .split 14 0x847184a78793987197409140917350734031974087a3a37143717031 1 10 (152481891742644) box27686_27_gram210 box27686_27_gram213
private theorem box27686_27_gram209_checked : box27686_27_gram209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram208_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram209_run box27686_27_gram209_left_eq box27686_27_gram209_right_eq box27686_27_gram210_checked box27686_27_gram213_checked

private def box27686_27_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram208_right.bind (run row27686Orientation.signs 6 0x907380919173974050737031))).map Grid.toRows)
private def box27686_27_gram216_run0 : Option (Grid 12) := box27686_27_gram216_run0Rows.map Grid.ofRows
private theorem box27686_27_gram216_run0_eq : (box27686_27_gram208_right.bind (run row27686Orientation.signs 6 0x907380919173974050737031)) = box27686_27_gram216_run0 := by decide +kernel

private theorem box27686_27_gram216_run : box27686_27_gram208_right.bind (run row27686Orientation.signs 6 0x907380919173974050737031) = box27686_27_gram216_run0 :=
  box27686_27_gram216_run0_eq

private def box27686_27_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram216_run0 0 0 1 10 (152481891742644) false).map Grid.toRows)
private def box27686_27_gram216_left : Option (Grid 12) := box27686_27_gram216_leftRows.map Grid.ofRows
private theorem box27686_27_gram216_left_eq : splitChild? row27686Orientation.signs box27686_27_gram216_run0 0 0 1 10 (152481891742644) false = box27686_27_gram216_left := by decide +kernel

private def box27686_27_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram216_run0 0 0 1 10 (152481891742644) true).map Grid.toRows)
private def box27686_27_gram216_right : Option (Grid 12) := box27686_27_gram216_rightRows.map Grid.ofRows
private theorem box27686_27_gram216_right_eq : splitChild? row27686Orientation.signs box27686_27_gram216_run0 0 0 1 10 (152481891742644) true = box27686_27_gram216_right := by decide +kernel

private def box27686_27_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram216_left.bind (run row27686Orientation.signs 9 0x84a78793987087a380a3a341a041a471a051))).map Grid.toRows)
private def box27686_27_gram217_run0 : Option (Grid 12) := box27686_27_gram217_run0Rows.map Grid.ofRows
private theorem box27686_27_gram217_run0_eq : (box27686_27_gram216_left.bind (run row27686Orientation.signs 9 0x84a78793987087a380a3a341a041a471a051)) = box27686_27_gram217_run0 := by decide +kernel

private theorem box27686_27_gram217_run : box27686_27_gram216_left.bind (run row27686Orientation.signs 9 0x84a78793987087a380a3a341a041a471a051) = box27686_27_gram217_run0 :=
  box27686_27_gram217_run0_eq

private def box27686_27_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram217_run0 0 0 1 7 (-129066113939666) false).map Grid.toRows)
private def box27686_27_gram217_left : Option (Grid 12) := box27686_27_gram217_leftRows.map Grid.ofRows
private theorem box27686_27_gram217_left_eq : splitChild? row27686Orientation.signs box27686_27_gram217_run0 0 0 1 7 (-129066113939666) false = box27686_27_gram217_left := by decide +kernel

private def box27686_27_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram217_run0 0 0 1 7 (-129066113939666) true).map Grid.toRows)
private def box27686_27_gram217_right : Option (Grid 12) := box27686_27_gram217_rightRows.map Grid.ofRows
private theorem box27686_27_gram217_right_eq : splitChild? row27686Orientation.signs box27686_27_gram217_run0 0 0 1 7 (-129066113939666) true = box27686_27_gram217_right := by decide +kernel

private def box27686_27_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram217_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b398b198b19398739173817390739740b39887a38793a983987352735371a341a041403132709840974087a38493907375a1a4718471a37143717031))).map Grid.toRows)
private def box27686_27_gram218_run0 : Option (Grid 12) := box27686_27_gram218_run0Rows.map Grid.ofRows
private theorem box27686_27_gram218_run0_eq : (box27686_27_gram217_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b398b198b19398739173817390739740b39887a38793a983987352735371a341a041403132709840974087a38493907375a1a4718471a37143717031)) = box27686_27_gram218_run0 := by decide +kernel

private def box27686_27_gram218_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram218_run0.bind (run row27686Orientation.signs 10 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81))).map Grid.toRows)
private def box27686_27_gram218_run32 : Option (Grid 12) := box27686_27_gram218_run32Rows.map Grid.ofRows
private theorem box27686_27_gram218_run32_eq : (box27686_27_gram218_run0.bind (run row27686Orientation.signs 10 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81)) = box27686_27_gram218_run32 := by decide +kernel

private theorem box27686_27_gram218_run : box27686_27_gram217_left.bind (run row27686Orientation.signs 42 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b398b198b19398739173817390739740b39887a38793a983987352735371a341a041403132709840974087a38493907375a1a4718471a37143717031) = box27686_27_gram218_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b398b198b19398739173817390739740b39887a38793a983987352735371a341a041403132709840974087a38493907375a1a4718471a37143717031 box27686_27_gram218_run0_eq (box27686_27_gram218_run32_eq)

def box27686_27_gram218 : Tree 12 := .close 42 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b398b198b19398739173817390739740b39887a38793a983987352735371a341a041403132709840974087a38493907375a1a4718471a37143717031
private theorem box27686_27_gram218_checked : box27686_27_gram218.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram217_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram218_run (by decide +kernel)

private def box27686_27_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram217_right.bind (run row27686Orientation.signs 10 0x9840974087a3849375a1a4718471a37143717031))).map Grid.toRows)
private def box27686_27_gram219_run0 : Option (Grid 12) := box27686_27_gram219_run0Rows.map Grid.ofRows
private theorem box27686_27_gram219_run0_eq : (box27686_27_gram217_right.bind (run row27686Orientation.signs 10 0x9840974087a3849375a1a4718471a37143717031)) = box27686_27_gram219_run0 := by decide +kernel

private theorem box27686_27_gram219_run : box27686_27_gram217_right.bind (run row27686Orientation.signs 10 0x9840974087a3849375a1a4718471a37143717031) = box27686_27_gram219_run0 :=
  box27686_27_gram219_run0_eq

private def box27686_27_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram219_run0 0 0 3 7 (-8911222923936) false).map Grid.toRows)
private def box27686_27_gram219_left : Option (Grid 12) := box27686_27_gram219_leftRows.map Grid.ofRows
private theorem box27686_27_gram219_left_eq : splitChild? row27686Orientation.signs box27686_27_gram219_run0 0 0 3 7 (-8911222923936) false = box27686_27_gram219_left := by decide +kernel

private def box27686_27_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram219_run0 0 0 3 7 (-8911222923936) true).map Grid.toRows)
private def box27686_27_gram219_right : Option (Grid 12) := box27686_27_gram219_rightRows.map Grid.ofRows
private theorem box27686_27_gram219_right_eq : splitChild? row27686Orientation.signs box27686_27_gram219_run0 0 0 3 7 (-8911222923936) true = box27686_27_gram219_right := by decide +kernel

private def box27686_27_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram219_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a8b198879398739173ba81a9409740b198b19398735273917381739073403132709740b39887a38793a9839873a37143717031))).map Grid.toRows)
private def box27686_27_gram220_run0 : Option (Grid 12) := box27686_27_gram220_run0Rows.map Grid.ofRows
private theorem box27686_27_gram220_run0_eq : (box27686_27_gram219_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a8b198879398739173ba81a9409740b198b19398735273917381739073403132709740b39887a38793a9839873a37143717031)) = box27686_27_gram220_run0 := by decide +kernel

private def box27686_27_gram220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram220_run0.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_27_gram220_run32 : Option (Grid 12) := box27686_27_gram220_run32Rows.map Grid.ofRows
private theorem box27686_27_gram220_run32_eq : (box27686_27_gram220_run0.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_27_gram220_run32 := by decide +kernel

private theorem box27686_27_gram220_run : box27686_27_gram219_left.bind (run row27686Orientation.signs 33 0x52b6b265b573b273b781b3a9a9b8b7a8b198879398739173ba81a9409740b198b19398735273917381739073403132709740b39887a38793a9839873a37143717031) = box27686_27_gram220_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x52b6b265b573b273b781b3a9a9b8b7a8b198879398739173ba81a9409740b198b19398735273917381739073403132709740b39887a38793a9839873a37143717031 box27686_27_gram220_run0_eq (box27686_27_gram220_run32_eq)

def box27686_27_gram220 : Tree 12 := .close 33 0x52b6b265b573b273b781b3a9a9b8b7a8b198879398739173ba81a9409740b198b19398735273917381739073403132709740b39887a38793a9839873a37143717031
private theorem box27686_27_gram220_checked : box27686_27_gram220.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram219_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram220_run (by decide +kernel)

private def box27686_27_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram219_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a8b198879398739173ba81a9409740b198b193a98398735273917381739073403132709740b39887a387939873537143717031))).map Grid.toRows)
private def box27686_27_gram221_run0 : Option (Grid 12) := box27686_27_gram221_run0Rows.map Grid.ofRows
private theorem box27686_27_gram221_run0_eq : (box27686_27_gram219_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a8b198879398739173ba81a9409740b198b193a98398735273917381739073403132709740b39887a387939873537143717031)) = box27686_27_gram221_run0 := by decide +kernel

private def box27686_27_gram221_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram221_run0.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_27_gram221_run32 : Option (Grid 12) := box27686_27_gram221_run32Rows.map Grid.ofRows
private theorem box27686_27_gram221_run32_eq : (box27686_27_gram221_run0.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_27_gram221_run32 := by decide +kernel

private theorem box27686_27_gram221_run : box27686_27_gram219_right.bind (run row27686Orientation.signs 33 0x52b6b265b573b273b781b3a9a9b8b7a8b198879398739173ba81a9409740b198b193a98398735273917381739073403132709740b39887a387939873537143717031) = box27686_27_gram221_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x52b6b265b573b273b781b3a9a9b8b7a8b198879398739173ba81a9409740b198b193a98398735273917381739073403132709740b39887a387939873537143717031 box27686_27_gram221_run0_eq (box27686_27_gram221_run32_eq)

def box27686_27_gram221 : Tree 12 := .close 33 0x52b6b265b573b273b781b3a9a9b8b7a8b198879398739173ba81a9409740b198b193a98398735273917381739073403132709740b39887a387939873537143717031
private theorem box27686_27_gram221_checked : box27686_27_gram221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram219_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram221_run (by decide +kernel)

def box27686_27_gram219 : Tree 12 := .split 10 0x9840974087a3849375a1a4718471a37143717031 3 7 (-8911222923936) box27686_27_gram220 box27686_27_gram221
private theorem box27686_27_gram219_checked : box27686_27_gram219.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram217_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram219_run box27686_27_gram219_left_eq box27686_27_gram219_right_eq box27686_27_gram220_checked box27686_27_gram221_checked

def box27686_27_gram217 : Tree 12 := .split 9 0x84a78793987087a380a3a341a041a471a051 1 7 (-129066113939666) box27686_27_gram218 box27686_27_gram219
private theorem box27686_27_gram217_checked : box27686_27_gram217.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram216_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram217_run box27686_27_gram217_left_eq box27686_27_gram217_right_eq box27686_27_gram218_checked box27686_27_gram219_checked

private def box27686_27_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram216_right.bind (run row27686Orientation.signs 11 0x984084938471981084a787a380a387a1a471a341a041))).map Grid.toRows)
private def box27686_27_gram222_run0 : Option (Grid 12) := box27686_27_gram222_run0Rows.map Grid.ofRows
private theorem box27686_27_gram222_run0_eq : (box27686_27_gram216_right.bind (run row27686Orientation.signs 11 0x984084938471981084a787a380a387a1a471a341a041)) = box27686_27_gram222_run0 := by decide +kernel

private theorem box27686_27_gram222_run : box27686_27_gram216_right.bind (run row27686Orientation.signs 11 0x984084938471981084a787a380a387a1a471a341a041) = box27686_27_gram222_run0 :=
  box27686_27_gram222_run0_eq

private def box27686_27_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram222_run0 0 0 1 7 (-129066113939666) false).map Grid.toRows)
private def box27686_27_gram222_left : Option (Grid 12) := box27686_27_gram222_leftRows.map Grid.ofRows
private theorem box27686_27_gram222_left_eq : splitChild? row27686Orientation.signs box27686_27_gram222_run0 0 0 1 7 (-129066113939666) false = box27686_27_gram222_left := by decide +kernel

private def box27686_27_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram222_run0 0 0 1 7 (-129066113939666) true).map Grid.toRows)
private def box27686_27_gram222_right : Option (Grid 12) := box27686_27_gram222_rightRows.map Grid.ofRows
private theorem box27686_27_gram222_right_eq : splitChild? row27686Orientation.signs box27686_27_gram222_run0 0 0 1 7 (-129066113939666) true = box27686_27_gram222_right := by decide +kernel

private def box27686_27_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram222_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b753b3a9a9b8b7a8b573ba81b781a940b7a8b1988793b193ba83a051b398a98398739173a041403132709740907375a1a471a37143717031))).map Grid.toRows)
private def box27686_27_gram223_run0 : Option (Grid 12) := box27686_27_gram223_run0Rows.map Grid.ofRows
private theorem box27686_27_gram223_run0_eq : (box27686_27_gram222_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b753b3a9a9b8b7a8b573ba81b781a940b7a8b1988793b193ba83a051b398a98398739173a041403132709740907375a1a471a37143717031)) = box27686_27_gram223_run0 := by decide +kernel

private def box27686_27_gram223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram223_run0.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_27_gram223_run32 : Option (Grid 12) := box27686_27_gram223_run32Rows.map Grid.ofRows
private theorem box27686_27_gram223_run32_eq : (box27686_27_gram223_run0.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_27_gram223_run32 := by decide +kernel

private theorem box27686_27_gram223_run : box27686_27_gram222_left.bind (run row27686Orientation.signs 33 0x52b6b265b573b2735273b753b3a9a9b8b7a8b573ba81b781a940b7a8b1988793b193ba83a051b398a98398739173a041403132709740907375a1a471a37143717031) = box27686_27_gram223_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x52b6b265b573b2735273b753b3a9a9b8b7a8b573ba81b781a940b7a8b1988793b193ba83a051b398a98398739173a041403132709740907375a1a471a37143717031 box27686_27_gram223_run0_eq (box27686_27_gram223_run32_eq)

def box27686_27_gram223 : Tree 12 := .close 33 0x52b6b265b573b2735273b753b3a9a9b8b7a8b573ba81b781a940b7a8b1988793b193ba83a051b398a98398739173a041403132709740907375a1a471a37143717031
private theorem box27686_27_gram223_checked : box27686_27_gram223.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram222_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram223_run (by decide +kernel)

private def box27686_27_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram222_right.bind (run row27686Orientation.signs 9 0xb39887939873974087a39073a471a3717031))).map Grid.toRows)
private def box27686_27_gram224_run0 : Option (Grid 12) := box27686_27_gram224_run0Rows.map Grid.ofRows
private theorem box27686_27_gram224_run0_eq : (box27686_27_gram222_right.bind (run row27686Orientation.signs 9 0xb39887939873974087a39073a471a3717031)) = box27686_27_gram224_run0 := by decide +kernel

private theorem box27686_27_gram224_run : box27686_27_gram222_right.bind (run row27686Orientation.signs 9 0xb39887939873974087a39073a471a3717031) = box27686_27_gram224_run0 :=
  box27686_27_gram224_run0_eq

private def box27686_27_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram224_run0 0 0 3 7 (-8911222923936) false).map Grid.toRows)
private def box27686_27_gram224_left : Option (Grid 12) := box27686_27_gram224_leftRows.map Grid.ofRows
private theorem box27686_27_gram224_left_eq : splitChild? row27686Orientation.signs box27686_27_gram224_run0 0 0 3 7 (-8911222923936) false = box27686_27_gram224_left := by decide +kernel

private def box27686_27_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram224_run0 0 0 3 7 (-8911222923936) true).map Grid.toRows)
private def box27686_27_gram224_right : Option (Grid 12) := box27686_27_gram224_rightRows.map Grid.ofRows
private theorem box27686_27_gram224_right_eq : splitChild? row27686Orientation.signs box27686_27_gram224_run0 0 0 3 7 (-8911222923936) true = box27686_27_gram224_right := by decide +kernel

private def box27686_27_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram224_left.bind (run row27686Orientation.signs 28 0x52b6b265b573b2735273b781b3a9a9b8b7a8b19887939873ba813270a9409740b19887a375a3b193a983987391738173a0739073a3717031))).map Grid.toRows)
private def box27686_27_gram225_run0 : Option (Grid 12) := box27686_27_gram225_run0Rows.map Grid.ofRows
private theorem box27686_27_gram225_run0_eq : (box27686_27_gram224_left.bind (run row27686Orientation.signs 28 0x52b6b265b573b2735273b781b3a9a9b8b7a8b19887939873ba813270a9409740b19887a375a3b193a983987391738173a0739073a3717031)) = box27686_27_gram225_run0 := by decide +kernel

private theorem box27686_27_gram225_run : box27686_27_gram224_left.bind (run row27686Orientation.signs 28 0x52b6b265b573b2735273b781b3a9a9b8b7a8b19887939873ba813270a9409740b19887a375a3b193a983987391738173a0739073a3717031) = box27686_27_gram225_run0 :=
  box27686_27_gram225_run0_eq

def box27686_27_gram225 : Tree 12 := .close 28 0x52b6b265b573b2735273b781b3a9a9b8b7a8b19887939873ba813270a9409740b19887a375a3b193a983987391738173a0739073a3717031
private theorem box27686_27_gram225_checked : box27686_27_gram225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram224_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram225_run (by decide +kernel)

private def box27686_27_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram224_right.bind (run row27686Orientation.signs 30 0x52b6b265b573b2735273b781b3a9a9b8b7a8b19887939873ba81a3413270a9409740b19887a375a3b193a983987391738173a0739073a37143717031))).map Grid.toRows)
private def box27686_27_gram226_run0 : Option (Grid 12) := box27686_27_gram226_run0Rows.map Grid.ofRows
private theorem box27686_27_gram226_run0_eq : (box27686_27_gram224_right.bind (run row27686Orientation.signs 30 0x52b6b265b573b2735273b781b3a9a9b8b7a8b19887939873ba81a3413270a9409740b19887a375a3b193a983987391738173a0739073a37143717031)) = box27686_27_gram226_run0 := by decide +kernel

private theorem box27686_27_gram226_run : box27686_27_gram224_right.bind (run row27686Orientation.signs 30 0x52b6b265b573b2735273b781b3a9a9b8b7a8b19887939873ba81a3413270a9409740b19887a375a3b193a983987391738173a0739073a37143717031) = box27686_27_gram226_run0 :=
  box27686_27_gram226_run0_eq

def box27686_27_gram226 : Tree 12 := .close 30 0x52b6b265b573b2735273b781b3a9a9b8b7a8b19887939873ba81a3413270a9409740b19887a375a3b193a983987391738173a0739073a37143717031
private theorem box27686_27_gram226_checked : box27686_27_gram226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram224_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram226_run (by decide +kernel)

def box27686_27_gram224 : Tree 12 := .split 9 0xb39887939873974087a39073a471a3717031 3 7 (-8911222923936) box27686_27_gram225 box27686_27_gram226
private theorem box27686_27_gram224_checked : box27686_27_gram224.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram222_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram224_run box27686_27_gram224_left_eq box27686_27_gram224_right_eq box27686_27_gram225_checked box27686_27_gram226_checked

def box27686_27_gram222 : Tree 12 := .split 11 0x984084938471981084a787a380a387a1a471a341a041 1 7 (-129066113939666) box27686_27_gram223 box27686_27_gram224
private theorem box27686_27_gram222_checked : box27686_27_gram222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram216_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram222_run box27686_27_gram222_left_eq box27686_27_gram222_right_eq box27686_27_gram223_checked box27686_27_gram224_checked

def box27686_27_gram216 : Tree 12 := .split 6 0x907380919173974050737031 1 10 (152481891742644) box27686_27_gram217 box27686_27_gram222
private theorem box27686_27_gram216_checked : box27686_27_gram216.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram208_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram216_run box27686_27_gram216_left_eq box27686_27_gram216_right_eq box27686_27_gram217_checked box27686_27_gram222_checked

def box27686_27_gram208 : Tree 12 := .split 5 0x974140319143a4714371 3 7 (-14799633971490) box27686_27_gram209 box27686_27_gram216
private theorem box27686_27_gram208_checked : box27686_27_gram208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram196_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram208_run box27686_27_gram208_left_eq box27686_27_gram208_right_eq box27686_27_gram209_checked box27686_27_gram216_checked

def box27686_27_gram196 : Tree 12 := .split 3 0x437575a154a1 1 7 (-139537192592443) box27686_27_gram197 box27686_27_gram208
theorem box27686_27_gram196_checked : box27686_27_gram196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram170_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram196_run box27686_27_gram196_left_eq box27686_27_gram196_right_eq box27686_27_gram197_checked box27686_27_gram208_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
