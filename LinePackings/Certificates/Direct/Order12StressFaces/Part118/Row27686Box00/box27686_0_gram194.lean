module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

/-! # Gram checks for row 27686 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_0_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram193_left.bind (run row27686Orientation.signs 12 0x84938091974198319140923084314031a9749143a4714371))).map Grid.toRows)
private def box27686_0_gram194_run0 : Option (Grid 12) := box27686_0_gram194_run0Rows.map Grid.ofRows
private theorem box27686_0_gram194_run0_eq : (box27686_0_gram193_left.bind (run row27686Orientation.signs 12 0x84938091974198319140923084314031a9749143a4714371)) = box27686_0_gram194_run0 := by decide +kernel

private theorem box27686_0_gram194_run : box27686_0_gram193_left.bind (run row27686Orientation.signs 12 0x84938091974198319140923084314031a9749143a4714371) = box27686_0_gram194_run0 :=
  box27686_0_gram194_run0_eq

private def box27686_0_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram194_run0 0 0 1 10 (132586579960203) false).map Grid.toRows)
private def box27686_0_gram194_left : Option (Grid 12) := box27686_0_gram194_leftRows.map Grid.ofRows
private theorem box27686_0_gram194_left_eq : splitChild? row27686Orientation.signs box27686_0_gram194_run0 0 0 1 10 (132586579960203) false = box27686_0_gram194_left := by decide +kernel

private def box27686_0_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram194_run0 0 0 1 10 (132586579960203) true).map Grid.toRows)
private def box27686_0_gram194_right : Option (Grid 12) := box27686_0_gram194_rightRows.map Grid.ofRows
private theorem box27686_0_gram194_right_eq : splitChild? row27686Orientation.signs box27686_0_gram194_run0 0 0 1 10 (132586579960203) true = box27686_0_gram194_right := by decide +kernel

private def box27686_0_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram194_left.bind (run row27686Orientation.signs 4 0x5471a34175a1a471))).map Grid.toRows)
private def box27686_0_gram195_run0 : Option (Grid 12) := box27686_0_gram195_run0Rows.map Grid.ofRows
private theorem box27686_0_gram195_run0_eq : (box27686_0_gram194_left.bind (run row27686Orientation.signs 4 0x5471a34175a1a471)) = box27686_0_gram195_run0 := by decide +kernel

private theorem box27686_0_gram195_run : box27686_0_gram194_left.bind (run row27686Orientation.signs 4 0x5471a34175a1a471) = box27686_0_gram195_run0 :=
  box27686_0_gram195_run0_eq

private def box27686_0_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram195_run0 0 0 3 7 (-2691797514579) false).map Grid.toRows)
private def box27686_0_gram195_left : Option (Grid 12) := box27686_0_gram195_leftRows.map Grid.ofRows
private theorem box27686_0_gram195_left_eq : splitChild? row27686Orientation.signs box27686_0_gram195_run0 0 0 3 7 (-2691797514579) false = box27686_0_gram195_left := by decide +kernel

private def box27686_0_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram195_run0 0 0 3 7 (-2691797514579) true).map Grid.toRows)
private def box27686_0_gram195_right : Option (Grid 12) := box27686_0_gram195_rightRows.map Grid.ofRows
private theorem box27686_0_gram195_right_eq : splitChild? row27686Orientation.signs box27686_0_gram195_run0 0 0 3 7 (-2691797514579) true = box27686_0_gram195_right := by decide +kernel

private def box27686_0_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram195_left.bind (run row27686Orientation.signs 24 0x7183817387a1874181a7817387a187418493987381738471984087938493807387a19871974087a39143a37143717031))).map Grid.toRows)
private def box27686_0_gram196_run0 : Option (Grid 12) := box27686_0_gram196_run0Rows.map Grid.ofRows
private theorem box27686_0_gram196_run0_eq : (box27686_0_gram195_left.bind (run row27686Orientation.signs 24 0x7183817387a1874181a7817387a187418493987381738471984087938493807387a19871974087a39143a37143717031)) = box27686_0_gram196_run0 := by decide +kernel

private theorem box27686_0_gram196_run : box27686_0_gram195_left.bind (run row27686Orientation.signs 24 0x7183817387a1874181a7817387a187418493987381738471984087938493807387a19871974087a39143a37143717031) = box27686_0_gram196_run0 :=
  box27686_0_gram196_run0_eq

def box27686_0_gram196 : Tree 12 := .close 24 0x7183817387a1874181a7817387a187418493987381738471984087938493807387a19871974087a39143a37143717031
private theorem box27686_0_gram196_checked : box27686_0_gram196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram195_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram196_run (by decide +kernel)

private def box27686_0_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram195_right.bind (run row27686Orientation.signs 32 0xa0848493a083a073807387a184a143918091a481a3879174978398739173817387a18741849397838173847187418490984084a58573807387a187a3a3717031))).map Grid.toRows)
private def box27686_0_gram197_run0 : Option (Grid 12) := box27686_0_gram197_run0Rows.map Grid.ofRows
private theorem box27686_0_gram197_run0_eq : (box27686_0_gram195_right.bind (run row27686Orientation.signs 32 0xa0848493a083a073807387a184a143918091a481a3879174978398739173817387a18741849397838173847187418490984084a58573807387a187a3a3717031)) = box27686_0_gram197_run0 := by decide +kernel

private theorem box27686_0_gram197_run : box27686_0_gram195_right.bind (run row27686Orientation.signs 32 0xa0848493a083a073807387a184a143918091a481a3879174978398739173817387a18741849397838173847187418490984084a58573807387a187a3a3717031) = box27686_0_gram197_run0 :=
  box27686_0_gram197_run0_eq

def box27686_0_gram197 : Tree 12 := .close 32 0xa0848493a083a073807387a184a143918091a481a3879174978398739173817387a18741849397838173847187418490984084a58573807387a187a3a3717031
private theorem box27686_0_gram197_checked : box27686_0_gram197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram195_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram197_run (by decide +kernel)

def box27686_0_gram195 : Tree 12 := .split 4 0x5471a34175a1a471 3 7 (-2691797514579) box27686_0_gram196 box27686_0_gram197
private theorem box27686_0_gram195_checked : box27686_0_gram195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram194_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram195_run box27686_0_gram195_left_eq box27686_0_gram195_right_eq box27686_0_gram196_checked box27686_0_gram197_checked

private def box27686_0_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram194_right.bind (run row27686Orientation.signs 4 0x504154a1a471a371))).map Grid.toRows)
private def box27686_0_gram198_run0 : Option (Grid 12) := box27686_0_gram198_run0Rows.map Grid.ofRows
private theorem box27686_0_gram198_run0_eq : (box27686_0_gram194_right.bind (run row27686Orientation.signs 4 0x504154a1a471a371)) = box27686_0_gram198_run0 := by decide +kernel

private theorem box27686_0_gram198_run : box27686_0_gram194_right.bind (run row27686Orientation.signs 4 0x504154a1a471a371) = box27686_0_gram198_run0 :=
  box27686_0_gram198_run0_eq

private def box27686_0_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram198_run0 0 0 3 7 (-2691797514579) false).map Grid.toRows)
private def box27686_0_gram198_left : Option (Grid 12) := box27686_0_gram198_leftRows.map Grid.ofRows
private theorem box27686_0_gram198_left_eq : splitChild? row27686Orientation.signs box27686_0_gram198_run0 0 0 3 7 (-2691797514579) false = box27686_0_gram198_left := by decide +kernel

private def box27686_0_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram198_run0 0 0 3 7 (-2691797514579) true).map Grid.toRows)
private def box27686_0_gram198_right : Option (Grid 12) := box27686_0_gram198_rightRows.map Grid.ofRows
private theorem box27686_0_gram198_right_eq : splitChild? row27686Orientation.signs box27686_0_gram198_run0 0 0 3 7 (-2691797514579) true = box27686_0_gram198_right := by decide +kernel

private def box27686_0_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram198_left.bind (run row27686Orientation.signs 15 0x8471974084a78793849380739871a04140313270974087a3a37143717031))).map Grid.toRows)
private def box27686_0_gram199_run0 : Option (Grid 12) := box27686_0_gram199_run0Rows.map Grid.ofRows
private theorem box27686_0_gram199_run0_eq : (box27686_0_gram198_left.bind (run row27686Orientation.signs 15 0x8471974084a78793849380739871a04140313270974087a3a37143717031)) = box27686_0_gram199_run0 := by decide +kernel

private theorem box27686_0_gram199_run : box27686_0_gram198_left.bind (run row27686Orientation.signs 15 0x8471974084a78793849380739871a04140313270974087a3a37143717031) = box27686_0_gram199_run0 :=
  box27686_0_gram199_run0_eq

private def box27686_0_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram199_run0 0 0 1 10 (144484250148832) false).map Grid.toRows)
private def box27686_0_gram199_left : Option (Grid 12) := box27686_0_gram199_leftRows.map Grid.ofRows
private theorem box27686_0_gram199_left_eq : splitChild? row27686Orientation.signs box27686_0_gram199_run0 0 0 1 10 (144484250148832) false = box27686_0_gram199_left := by decide +kernel

private def box27686_0_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram199_run0 0 0 1 10 (144484250148832) true).map Grid.toRows)
private def box27686_0_gram199_right : Option (Grid 12) := box27686_0_gram199_rightRows.map Grid.ofRows
private theorem box27686_0_gram199_right_eq : splitChild? row27686Orientation.signs box27686_0_gram199_run0 0 0 1 10 (144484250148832) true = box27686_0_gram199_right := by decide +kernel

private def box27686_0_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram199_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a273a341a490b3a9b398b79497a390a3a983b783987352735371a341a041a490a940b39887a375a390a38793a9839873a341a041a940984084a787a380a38793849375a1a471a371a051a34180419840))).map Grid.toRows)
private def box27686_0_gram200_run0 : Option (Grid 12) := box27686_0_gram200_run0Rows.map Grid.ofRows
private theorem box27686_0_gram200_run0_eq : (box27686_0_gram199_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a273a341a490b3a9b398b79497a390a3a983b783987352735371a341a041a490a940b39887a375a390a38793a9839873a341a041a940984084a787a380a38793849375a1a471a371a051a34180419840)) = box27686_0_gram200_run0 := by decide +kernel

private def box27686_0_gram200_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram200_run0.bind (run row27686Orientation.signs 11 0x52b6b2a3b573a273a341a490b3a9b398b79497a390a3))).map Grid.toRows)
private def box27686_0_gram200_run32 : Option (Grid 12) := box27686_0_gram200_run32Rows.map Grid.ofRows
private theorem box27686_0_gram200_run32_eq : (box27686_0_gram200_run0.bind (run row27686Orientation.signs 11 0x52b6b2a3b573a273a341a490b3a9b398b79497a390a3)) = box27686_0_gram200_run32 := by decide +kernel

private theorem box27686_0_gram200_run : box27686_0_gram199_left.bind (run row27686Orientation.signs 43 0x52b6b2a3b573a273a341a490b3a9b398b79497a390a3a983b783987352735371a341a041a490a940b39887a375a390a38793a9839873a341a041a940984084a787a380a38793849375a1a471a371a051a34180419840) = box27686_0_gram200_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x52b6b2a3b573a273a341a490b3a9b398b79497a390a3a983b783987352735371a341a041a490a940b39887a375a390a38793a9839873a341a041a940984084a787a380a38793849375a1a471a371a051a34180419840 box27686_0_gram200_run0_eq (box27686_0_gram200_run32_eq)

def box27686_0_gram200 : Tree 12 := .close 43 0x52b6b2a3b573a273a341a490b3a9b398b79497a390a3a983b783987352735371a341a041a490a940b39887a375a390a38793a9839873a341a041a940984084a787a380a38793849375a1a471a371a051a34180419840
private theorem box27686_0_gram200_checked : box27686_0_gram200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram199_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram200_run (by decide +kernel)

private def box27686_0_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram199_right.bind (run row27686Orientation.signs 10 0xa041a940984080a375a1a471a371a051a0418041))).map Grid.toRows)
private def box27686_0_gram201_run0 : Option (Grid 12) := box27686_0_gram201_run0Rows.map Grid.ofRows
private theorem box27686_0_gram201_run0_eq : (box27686_0_gram199_right.bind (run row27686Orientation.signs 10 0xa041a940984080a375a1a471a371a051a0418041)) = box27686_0_gram201_run0 := by decide +kernel

private theorem box27686_0_gram201_run : box27686_0_gram199_right.bind (run row27686Orientation.signs 10 0xa041a940984080a375a1a471a371a051a0418041) = box27686_0_gram201_run0 :=
  box27686_0_gram201_run0_eq

private def box27686_0_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram201_run0 0 0 1 7 (-96893569394316) false).map Grid.toRows)
private def box27686_0_gram201_left : Option (Grid 12) := box27686_0_gram201_leftRows.map Grid.ofRows
private theorem box27686_0_gram201_left_eq : splitChild? row27686Orientation.signs box27686_0_gram201_run0 0 0 1 7 (-96893569394316) false = box27686_0_gram201_left := by decide +kernel

private def box27686_0_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram201_run0 0 0 1 7 (-96893569394316) true).map Grid.toRows)
private def box27686_0_gram201_right : Option (Grid 12) := box27686_0_gram201_rightRows.map Grid.ofRows
private theorem box27686_0_gram201_right_eq : splitChild? row27686Orientation.signs box27686_0_gram201_run0 0 0 1 7 (-96893569394316) true = box27686_0_gram201_right := by decide +kernel

private def box27686_0_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram201_left.bind (run row27686Orientation.signs 32 0xb763b7537653b792769296726352537192a0632063b9b3a973a8b398a387b79497a387a375a392a38793a9839873a273527360525371a341a0415031a4903270a940974075a390a3a983527375a1a471a37153717031))).map Grid.toRows)
private def box27686_0_gram202_run0 : Option (Grid 12) := box27686_0_gram202_run0Rows.map Grid.ofRows
private theorem box27686_0_gram202_run0_eq : (box27686_0_gram201_left.bind (run row27686Orientation.signs 32 0xb763b7537653b792769296726352537192a0632063b9b3a973a8b398a387b79497a387a375a392a38793a9839873a273527360525371a341a0415031a4903270a940974075a390a3a983527375a1a471a37153717031)) = box27686_0_gram202_run0 := by decide +kernel

private def box27686_0_gram202_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram202_run0.bind (run row27686Orientation.signs 11 0xb763b7537653b792769296726352537192a0632063b9))).map Grid.toRows)
private def box27686_0_gram202_run32 : Option (Grid 12) := box27686_0_gram202_run32Rows.map Grid.ofRows
private theorem box27686_0_gram202_run32_eq : (box27686_0_gram202_run0.bind (run row27686Orientation.signs 11 0xb763b7537653b792769296726352537192a0632063b9)) = box27686_0_gram202_run32 := by decide +kernel

private theorem box27686_0_gram202_run : box27686_0_gram201_left.bind (run row27686Orientation.signs 43 0xb763b7537653b792769296726352537192a0632063b9b3a973a8b398a387b79497a387a375a392a38793a9839873a273527360525371a341a0415031a4903270a940974075a390a3a983527375a1a471a37153717031) = box27686_0_gram202_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xb763b7537653b792769296726352537192a0632063b9b3a973a8b398a387b79497a387a375a392a38793a9839873a273527360525371a341a0415031a4903270a940974075a390a3a983527375a1a471a37153717031 box27686_0_gram202_run0_eq (box27686_0_gram202_run32_eq)

def box27686_0_gram202 : Tree 12 := .close 43 0xb763b7537653b792769296726352537192a0632063b9b3a973a8b398a387b79497a387a375a392a38793a9839873a273527360525371a341a0415031a4903270a940974075a390a3a983527375a1a471a37153717031
private theorem box27686_0_gram202_checked : box27686_0_gram202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram201_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram202_run (by decide +kernel)

private def box27686_0_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram201_right.bind (run row27686Orientation.signs 22 0x52b6b2a3b573b7923210b398b79497a375a392a3a9839873a2735273217353713270974087a375a3a3717031))).map Grid.toRows)
private def box27686_0_gram203_run0 : Option (Grid 12) := box27686_0_gram203_run0Rows.map Grid.ofRows
private theorem box27686_0_gram203_run0_eq : (box27686_0_gram201_right.bind (run row27686Orientation.signs 22 0x52b6b2a3b573b7923210b398b79497a375a392a3a9839873a2735273217353713270974087a375a3a3717031)) = box27686_0_gram203_run0 := by decide +kernel

private theorem box27686_0_gram203_run : box27686_0_gram201_right.bind (run row27686Orientation.signs 22 0x52b6b2a3b573b7923210b398b79497a375a392a3a9839873a2735273217353713270974087a375a3a3717031) = box27686_0_gram203_run0 :=
  box27686_0_gram203_run0_eq

def box27686_0_gram203 : Tree 12 := .close 22 0x52b6b2a3b573b7923210b398b79497a375a392a3a9839873a2735273217353713270974087a375a3a3717031
private theorem box27686_0_gram203_checked : box27686_0_gram203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram201_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram203_run (by decide +kernel)

def box27686_0_gram201 : Tree 12 := .split 10 0xa041a940984080a375a1a471a371a051a0418041 1 7 (-96893569394316) box27686_0_gram202 box27686_0_gram203
private theorem box27686_0_gram201_checked : box27686_0_gram201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram199_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram201_run box27686_0_gram201_left_eq box27686_0_gram201_right_eq box27686_0_gram202_checked box27686_0_gram203_checked

def box27686_0_gram199 : Tree 12 := .split 15 0x8471974084a78793849380739871a04140313270974087a3a37143717031 1 10 (144484250148832) box27686_0_gram200 box27686_0_gram201
private theorem box27686_0_gram199_checked : box27686_0_gram199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram198_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram199_run box27686_0_gram199_left_eq box27686_0_gram199_right_eq box27686_0_gram200_checked box27686_0_gram201_checked

private def box27686_0_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram198_right.bind (run row27686Orientation.signs 6 0x849398408073327087a37031))).map Grid.toRows)
private def box27686_0_gram204_run0 : Option (Grid 12) := box27686_0_gram204_run0Rows.map Grid.ofRows
private theorem box27686_0_gram204_run0_eq : (box27686_0_gram198_right.bind (run row27686Orientation.signs 6 0x849398408073327087a37031)) = box27686_0_gram204_run0 := by decide +kernel

private theorem box27686_0_gram204_run : box27686_0_gram198_right.bind (run row27686Orientation.signs 6 0x849398408073327087a37031) = box27686_0_gram204_run0 :=
  box27686_0_gram204_run0_eq

private def box27686_0_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram204_run0 0 0 1 10 (144484250148832) false).map Grid.toRows)
private def box27686_0_gram204_left : Option (Grid 12) := box27686_0_gram204_leftRows.map Grid.ofRows
private theorem box27686_0_gram204_left_eq : splitChild? row27686Orientation.signs box27686_0_gram204_run0 0 0 1 10 (144484250148832) false = box27686_0_gram204_left := by decide +kernel

private def box27686_0_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram204_run0 0 0 1 10 (144484250148832) true).map Grid.toRows)
private def box27686_0_gram204_right : Option (Grid 12) := box27686_0_gram204_rightRows.map Grid.ofRows
private theorem box27686_0_gram204_right_eq : splitChild? row27686Orientation.signs box27686_0_gram204_run0 0 0 1 10 (144484250148832) true = box27686_0_gram204_right := by decide +kernel

private def box27686_0_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram204_left.bind (run row27686Orientation.signs 32 0x10535372507252b6b2a3b573a273a341a490b3a9b398a983b78390839873807380918741a341a490a9409740b398b794917497a387a390a38493a983987381738741a341a490974087a390a38493a983847197418741a341a490984084a5917497a38493a98385738741984084a58493857380738571a9409840843087a380a3a341a0415041527387a175a154a1a471a051))).map Grid.toRows)
private def box27686_0_gram205_run0 : Option (Grid 12) := box27686_0_gram205_run0Rows.map Grid.ofRows
private theorem box27686_0_gram205_run0_eq : (box27686_0_gram204_left.bind (run row27686Orientation.signs 32 0x10535372507252b6b2a3b573a273a341a490b3a9b398a983b78390839873807380918741a341a490a9409740b398b794917497a387a390a38493a983987381738741a341a490974087a390a38493a983847197418741a341a490984084a5917497a38493a98385738741984084a58493857380738571a9409840843087a380a3a341a0415041527387a175a154a1a471a051)) = box27686_0_gram205_run0 := by decide +kernel

private def box27686_0_gram205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram205_run0.bind (run row27686Orientation.signs 32 0x10535372507252b6b2a3b573a273a341a490b3a9b398a983b78390839873807380918741a341a490a9409740b398b794917497a387a390a38493a983987381738741a341a490974087a390a38493a9838471))).map Grid.toRows)
private def box27686_0_gram205_run32 : Option (Grid 12) := box27686_0_gram205_run32Rows.map Grid.ofRows
private theorem box27686_0_gram205_run32_eq : (box27686_0_gram205_run0.bind (run row27686Orientation.signs 32 0x10535372507252b6b2a3b573a273a341a490b3a9b398a983b78390839873807380918741a341a490a9409740b398b794917497a387a390a38493a983987381738741a341a490974087a390a38493a9838471)) = box27686_0_gram205_run32 := by decide +kernel

private def box27686_0_gram205_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram205_run32.bind (run row27686Orientation.signs 9 0x10535372507252b6b2a3b573a273a341a490))).map Grid.toRows)
private def box27686_0_gram205_run64 : Option (Grid 12) := box27686_0_gram205_run64Rows.map Grid.ofRows
private theorem box27686_0_gram205_run64_eq : (box27686_0_gram205_run32.bind (run row27686Orientation.signs 9 0x10535372507252b6b2a3b573a273a341a490)) = box27686_0_gram205_run64 := by decide +kernel

private theorem box27686_0_gram205_run : box27686_0_gram204_left.bind (run row27686Orientation.signs 73 0x10535372507252b6b2a3b573a273a341a490b3a9b398a983b78390839873807380918741a341a490a9409740b398b794917497a387a390a38493a983987381738741a341a490974087a390a38493a983847197418741a341a490984084a5917497a38493a98385738741984084a58493857380738571a9409840843087a380a3a341a0415041527387a175a154a1a471a051) = box27686_0_gram205_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x10535372507252b6b2a3b573a273a341a490b3a9b398a983b78390839873807380918741a341a490a9409740b398b794917497a387a390a38493a983987381738741a341a490974087a390a38493a983847197418741a341a490984084a5917497a38493a98385738741984084a58493857380738571a9409840843087a380a3a341a0415041527387a175a154a1a471a051 box27686_0_gram205_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x10535372507252b6b2a3b573a273a341a490b3a9b398a983b78390839873807380918741a341a490a9409740b398b794917497a387a390a38493a983987381738741a341a490974087a390a38493a9838471 box27686_0_gram205_run32_eq (box27686_0_gram205_run64_eq))

def box27686_0_gram205 : Tree 12 := .close 73 0x10535372507252b6b2a3b573a273a341a490b3a9b398a983b78390839873807380918741a341a490a9409740b398b794917497a387a390a38493a983987381738741a341a490974087a390a38493a983847197418741a341a490984084a5917497a38493a98385738741984084a58493857380738571a9409840843087a380a3a341a0415041527387a175a154a1a471a051
private theorem box27686_0_gram205_checked : box27686_0_gram205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram204_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram205_run (by decide +kernel)

private def box27686_0_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram204_right.bind (run row27686Orientation.signs 32 0x8471874184a784938741984084a784938741984084a784938741984084a787418493984084a787418493984084938073a940984084a787a38073a051a34187a387a1a471a341))).map Grid.toRows)
private def box27686_0_gram206_run0 : Option (Grid 12) := box27686_0_gram206_run0Rows.map Grid.ofRows
private theorem box27686_0_gram206_run0_eq : (box27686_0_gram204_right.bind (run row27686Orientation.signs 32 0x8471874184a784938741984084a784938741984084a784938741984084a787418493984084a787418493984084938073a940984084a787a38073a051a34187a387a1a471a341)) = box27686_0_gram206_run0 := by decide +kernel

private def box27686_0_gram206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram206_run0.bind (run row27686Orientation.signs 3 0x8471874184a7))).map Grid.toRows)
private def box27686_0_gram206_run32 : Option (Grid 12) := box27686_0_gram206_run32Rows.map Grid.ofRows
private theorem box27686_0_gram206_run32_eq : (box27686_0_gram206_run0.bind (run row27686Orientation.signs 3 0x8471874184a7)) = box27686_0_gram206_run32 := by decide +kernel

private theorem box27686_0_gram206_run : box27686_0_gram204_right.bind (run row27686Orientation.signs 35 0x8471874184a784938741984084a784938741984084a784938741984084a787418493984084a787418493984084938073a940984084a787a38073a051a34187a387a1a471a341) = box27686_0_gram206_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x8471874184a784938741984084a784938741984084a784938741984084a787418493984084a787418493984084938073a940984084a787a38073a051a34187a387a1a471a341 box27686_0_gram206_run0_eq (box27686_0_gram206_run32_eq)

private def box27686_0_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram206_run32 0 0 1 7 (-96893569394316) false).map Grid.toRows)
private def box27686_0_gram206_left : Option (Grid 12) := box27686_0_gram206_leftRows.map Grid.ofRows
private theorem box27686_0_gram206_left_eq : splitChild? row27686Orientation.signs box27686_0_gram206_run32 0 0 1 7 (-96893569394316) false = box27686_0_gram206_left := by decide +kernel

private def box27686_0_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram206_run32 0 0 1 7 (-96893569394316) true).map Grid.toRows)
private def box27686_0_gram206_right : Option (Grid 12) := box27686_0_gram206_rightRows.map Grid.ofRows
private theorem box27686_0_gram206_right_eq : splitChild? row27686Orientation.signs box27686_0_gram206_run32 0 0 1 7 (-96893569394316) true = box27686_0_gram206_right := by decide +kernel

private def box27686_0_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram206_left.bind (run row27686Orientation.signs 32 0x75b3b7637653b7926352763292a032a0a94063b9b3a9b398b794a09497a3a9839873a273527363725371a341a0414031a4903270a940974090a3a983a073765375a1a471a371437170319840))).map Grid.toRows)
private def box27686_0_gram207_run0 : Option (Grid 12) := box27686_0_gram207_run0Rows.map Grid.ofRows
private theorem box27686_0_gram207_run0_eq : (box27686_0_gram206_left.bind (run row27686Orientation.signs 32 0x75b3b7637653b7926352763292a032a0a94063b9b3a9b398b794a09497a3a9839873a273527363725371a341a0414031a4903270a940974090a3a983a073765375a1a471a371437170319840)) = box27686_0_gram207_run0 := by decide +kernel

private def box27686_0_gram207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram207_run0.bind (run row27686Orientation.signs 6 0x75b3b7637653b79263527632))).map Grid.toRows)
private def box27686_0_gram207_run32 : Option (Grid 12) := box27686_0_gram207_run32Rows.map Grid.ofRows
private theorem box27686_0_gram207_run32_eq : (box27686_0_gram207_run0.bind (run row27686Orientation.signs 6 0x75b3b7637653b79263527632)) = box27686_0_gram207_run32 := by decide +kernel

private theorem box27686_0_gram207_run : box27686_0_gram206_left.bind (run row27686Orientation.signs 38 0x75b3b7637653b7926352763292a032a0a94063b9b3a9b398b794a09497a3a9839873a273527363725371a341a0414031a4903270a940974090a3a983a073765375a1a471a371437170319840) = box27686_0_gram207_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x75b3b7637653b7926352763292a032a0a94063b9b3a9b398b794a09497a3a9839873a273527363725371a341a0414031a4903270a940974090a3a983a073765375a1a471a371437170319840 box27686_0_gram207_run0_eq (box27686_0_gram207_run32_eq)

def box27686_0_gram207 : Tree 12 := .close 38 0x75b3b7637653b7926352763292a032a0a94063b9b3a9b398b794a09497a3a9839873a273527363725371a341a0414031a4903270a940974090a3a983a073765375a1a471a371437170319840
private theorem box27686_0_gram207_checked : box27686_0_gram207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram206_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram207_run (by decide +kernel)

private def box27686_0_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram206_right.bind (run row27686Orientation.signs 32 0xa59898b695b685b696a5b5739573b79296718571a651a621862192a0a940b39895b661a5b26592a390a387939873b573a2738273527381732173769296725371a0515031a62197403210b39861a5a675b79497a387a375a392a390a38793a983b7839873a273217353718741a341403132709740957487a3849375a1a4718471a371437170319840))).map Grid.toRows)
private def box27686_0_gram208_run0 : Option (Grid 12) := box27686_0_gram208_run0Rows.map Grid.ofRows
private theorem box27686_0_gram208_run0_eq : (box27686_0_gram206_right.bind (run row27686Orientation.signs 32 0xa59898b695b685b696a5b5739573b79296718571a651a621862192a0a940b39895b661a5b26592a390a387939873b573a2738273527381732173769296725371a0515031a62197403210b39861a5a675b79497a387a375a392a390a38793a983b7839873a273217353718741a341403132709740957487a3849375a1a4718471a371437170319840)) = box27686_0_gram208_run0 := by decide +kernel

private def box27686_0_gram208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram208_run0.bind (run row27686Orientation.signs 32 0xa59898b695b685b696a5b5739573b79296718571a651a621862192a0a940b39895b661a5b26592a390a387939873b573a2738273527381732173769296725371a0515031a6219740))).map Grid.toRows)
private def box27686_0_gram208_run32 : Option (Grid 12) := box27686_0_gram208_run32Rows.map Grid.ofRows
private theorem box27686_0_gram208_run32_eq : (box27686_0_gram208_run0.bind (run row27686Orientation.signs 32 0xa59898b695b685b696a5b5739573b79296718571a651a621862192a0a940b39895b661a5b26592a390a387939873b573a2738273527381732173769296725371a0515031a6219740)) = box27686_0_gram208_run32 := by decide +kernel

private def box27686_0_gram208_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram208_run32.bind (run row27686Orientation.signs 4 0xa59898b695b685b6))).map Grid.toRows)
private def box27686_0_gram208_run64 : Option (Grid 12) := box27686_0_gram208_run64Rows.map Grid.ofRows
private theorem box27686_0_gram208_run64_eq : (box27686_0_gram208_run32.bind (run row27686Orientation.signs 4 0xa59898b695b685b6)) = box27686_0_gram208_run64 := by decide +kernel

private theorem box27686_0_gram208_run : box27686_0_gram206_right.bind (run row27686Orientation.signs 68 0xa59898b695b685b696a5b5739573b79296718571a651a621862192a0a940b39895b661a5b26592a390a387939873b573a2738273527381732173769296725371a0515031a62197403210b39861a5a675b79497a387a375a392a390a38793a983b7839873a273217353718741a341403132709740957487a3849375a1a4718471a371437170319840) = box27686_0_gram208_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0xa59898b695b685b696a5b5739573b79296718571a651a621862192a0a940b39895b661a5b26592a390a387939873b573a2738273527381732173769296725371a0515031a62197403210b39861a5a675b79497a387a375a392a390a38793a983b7839873a273217353718741a341403132709740957487a3849375a1a4718471a371437170319840 box27686_0_gram208_run0_eq (run_from_eq row27686Orientation.signs 32 4 0xa59898b695b685b696a5b5739573b79296718571a651a621862192a0a940b39895b661a5b26592a390a387939873b573a2738273527381732173769296725371a0515031a6219740 box27686_0_gram208_run32_eq (box27686_0_gram208_run64_eq))

def box27686_0_gram208 : Tree 12 := .close 68 0xa59898b695b685b696a5b5739573b79296718571a651a621862192a0a940b39895b661a5b26592a390a387939873b573a2738273527381732173769296725371a0515031a62197403210b39861a5a675b79497a387a375a392a390a38793a983b7839873a273217353718741a341403132709740957487a3849375a1a4718471a371437170319840
private theorem box27686_0_gram208_checked : box27686_0_gram208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram206_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram208_run (by decide +kernel)

def box27686_0_gram206 : Tree 12 := .split 35 0x8471874184a784938741984084a784938741984084a784938741984084a787418493984084a787418493984084938073a940984084a787a38073a051a34187a387a1a471a341 1 7 (-96893569394316) box27686_0_gram207 box27686_0_gram208
private theorem box27686_0_gram206_checked : box27686_0_gram206.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram204_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram206_run box27686_0_gram206_left_eq box27686_0_gram206_right_eq box27686_0_gram207_checked box27686_0_gram208_checked

def box27686_0_gram204 : Tree 12 := .split 6 0x849398408073327087a37031 1 10 (144484250148832) box27686_0_gram205 box27686_0_gram206
private theorem box27686_0_gram204_checked : box27686_0_gram204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram198_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram204_run box27686_0_gram204_left_eq box27686_0_gram204_right_eq box27686_0_gram205_checked box27686_0_gram206_checked

def box27686_0_gram198 : Tree 12 := .split 4 0x504154a1a471a371 3 7 (-2691797514579) box27686_0_gram199 box27686_0_gram204
private theorem box27686_0_gram198_checked : box27686_0_gram198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram194_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram198_run box27686_0_gram198_left_eq box27686_0_gram198_right_eq box27686_0_gram199_checked box27686_0_gram204_checked

def box27686_0_gram194 : Tree 12 := .split 12 0x84938091974198319140923084314031a9749143a4714371 1 10 (132586579960203) box27686_0_gram195 box27686_0_gram198
theorem box27686_0_gram194_checked : box27686_0_gram194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram193_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram194_run box27686_0_gram194_left_eq box27686_0_gram194_right_eq box27686_0_gram195_checked box27686_0_gram198_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
