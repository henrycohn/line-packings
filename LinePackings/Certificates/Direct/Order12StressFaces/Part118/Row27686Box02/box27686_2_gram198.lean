module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

/-! # Gram checks for row 27686 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_2_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram197_left.bind (run row27686Orientation.signs 6 0xa941954140319143a4714371))).map Grid.toRows)
private def box27686_2_gram198_run0 : Option (Grid 12) := box27686_2_gram198_run0Rows.map Grid.ofRows
private theorem box27686_2_gram198_run0_eq : (box27686_2_gram197_left.bind (run row27686Orientation.signs 6 0xa941954140319143a4714371)) = box27686_2_gram198_run0 := by decide +kernel

private theorem box27686_2_gram198_run : box27686_2_gram197_left.bind (run row27686Orientation.signs 6 0xa941954140319143a4714371) = box27686_2_gram198_run0 :=
  box27686_2_gram198_run0_eq

private def box27686_2_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram198_run0 0 0 1 10 (133219048460435) false).map Grid.toRows)
private def box27686_2_gram198_left : Option (Grid 12) := box27686_2_gram198_leftRows.map Grid.ofRows
private theorem box27686_2_gram198_left_eq : splitChild? row27686Orientation.signs box27686_2_gram198_run0 0 0 1 10 (133219048460435) false = box27686_2_gram198_left := by decide +kernel

private def box27686_2_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram198_run0 0 0 1 10 (133219048460435) true).map Grid.toRows)
private def box27686_2_gram198_right : Option (Grid 12) := box27686_2_gram198_rightRows.map Grid.ofRows
private theorem box27686_2_gram198_right_eq : splitChild? row27686Orientation.signs box27686_2_gram198_run0 0 0 1 10 (133219048460435) true = box27686_2_gram198_right := by decide +kernel

private def box27686_2_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram198_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_2_gram199_run0 : Option (Grid 12) := box27686_2_gram199_run0Rows.map Grid.ofRows
private theorem box27686_2_gram199_run0_eq : (box27686_2_gram198_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_2_gram199_run0 := by decide +kernel

private theorem box27686_2_gram199_run : box27686_2_gram198_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_2_gram199_run0 :=
  box27686_2_gram199_run0_eq

private def box27686_2_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram199_run0 0 0 3 7 (-1872162220327) false).map Grid.toRows)
private def box27686_2_gram199_left : Option (Grid 12) := box27686_2_gram199_leftRows.map Grid.ofRows
private theorem box27686_2_gram199_left_eq : splitChild? row27686Orientation.signs box27686_2_gram199_run0 0 0 3 7 (-1872162220327) false = box27686_2_gram199_left := by decide +kernel

private def box27686_2_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram199_run0 0 0 3 7 (-1872162220327) true).map Grid.toRows)
private def box27686_2_gram199_right : Option (Grid 12) := box27686_2_gram199_rightRows.map Grid.ofRows
private theorem box27686_2_gram199_right_eq : splitChild? row27686Orientation.signs box27686_2_gram199_run0 0 0 3 7 (-1872162220327) true = box27686_2_gram199_right := by decide +kernel

private def box27686_2_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram199_left.bind (run row27686Orientation.signs 32 0x97a387a38493a341a49098408493a98380738471a3418041a490984087a38493a983a3418041a49098408493a9839840849380918471984084a7879384939871a940974080739741a041403187a3a0739143a37143717031))).map Grid.toRows)
private def box27686_2_gram200_run0 : Option (Grid 12) := box27686_2_gram200_run0Rows.map Grid.ofRows
private theorem box27686_2_gram200_run0_eq : (box27686_2_gram199_left.bind (run row27686Orientation.signs 32 0x97a387a38493a341a49098408493a98380738471a3418041a490984087a38493a983a3418041a49098408493a9839840849380918471984084a7879384939871a940974080739741a041403187a3a0739143a37143717031)) = box27686_2_gram200_run0 := by decide +kernel

private def box27686_2_gram200_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram200_run0.bind (run row27686Orientation.signs 12 0x97a387a38493a341a49098408493a98380738471a3418041))).map Grid.toRows)
private def box27686_2_gram200_run32 : Option (Grid 12) := box27686_2_gram200_run32Rows.map Grid.ofRows
private theorem box27686_2_gram200_run32_eq : (box27686_2_gram200_run0.bind (run row27686Orientation.signs 12 0x97a387a38493a341a49098408493a98380738471a3418041)) = box27686_2_gram200_run32 := by decide +kernel

private theorem box27686_2_gram200_run : box27686_2_gram199_left.bind (run row27686Orientation.signs 44 0x97a387a38493a341a49098408493a98380738471a3418041a490984087a38493a983a3418041a49098408493a9839840849380918471984084a7879384939871a940974080739741a041403187a3a0739143a37143717031) = box27686_2_gram200_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x97a387a38493a341a49098408493a98380738471a3418041a490984087a38493a983a3418041a49098408493a9839840849380918471984084a7879384939871a940974080739741a041403187a3a0739143a37143717031 box27686_2_gram200_run0_eq (box27686_2_gram200_run32_eq)

private def box27686_2_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram200_run32 0 0 1 7 (-97657554191197) false).map Grid.toRows)
private def box27686_2_gram200_left : Option (Grid 12) := box27686_2_gram200_leftRows.map Grid.ofRows
private theorem box27686_2_gram200_left_eq : splitChild? row27686Orientation.signs box27686_2_gram200_run32 0 0 1 7 (-97657554191197) false = box27686_2_gram200_left := by decide +kernel

private def box27686_2_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram200_run32 0 0 1 7 (-97657554191197) true).map Grid.toRows)
private def box27686_2_gram200_right : Option (Grid 12) := box27686_2_gram200_rightRows.map Grid.ofRows
private theorem box27686_2_gram200_right_eq : splitChild? row27686Orientation.signs box27686_2_gram200_run32 0 0 1 7 (-97657554191197) true = box27686_2_gram200_right := by decide +kernel

private def box27686_2_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram200_left.bind (run row27686Orientation.signs 15 0xa094a08480a38493a983a0839873a0738073a4718471a371437187417031))).map Grid.toRows)
private def box27686_2_gram201_run0 : Option (Grid 12) := box27686_2_gram201_run0Rows.map Grid.ofRows
private theorem box27686_2_gram201_run0_eq : (box27686_2_gram200_left.bind (run row27686Orientation.signs 15 0xa094a08480a38493a983a0839873a0738073a4718471a371437187417031)) = box27686_2_gram201_run0 := by decide +kernel

private theorem box27686_2_gram201_run : box27686_2_gram200_left.bind (run row27686Orientation.signs 15 0xa094a08480a38493a983a0839873a0738073a4718471a371437187417031) = box27686_2_gram201_run0 :=
  box27686_2_gram201_run0_eq

def box27686_2_gram201 : Tree 12 := .close 15 0xa094a08480a38493a983a0839873a0738073a4718471a371437187417031
private theorem box27686_2_gram201_checked : box27686_2_gram201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram200_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram201_run (by decide +kernel)

private def box27686_2_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram200_right.bind (run row27686Orientation.signs 13 0x40a884a780a4a0948493a983807387a1a471a371437187417031))).map Grid.toRows)
private def box27686_2_gram202_run0 : Option (Grid 12) := box27686_2_gram202_run0Rows.map Grid.ofRows
private theorem box27686_2_gram202_run0_eq : (box27686_2_gram200_right.bind (run row27686Orientation.signs 13 0x40a884a780a4a0948493a983807387a1a471a371437187417031)) = box27686_2_gram202_run0 := by decide +kernel

private theorem box27686_2_gram202_run : box27686_2_gram200_right.bind (run row27686Orientation.signs 13 0x40a884a780a4a0948493a983807387a1a471a371437187417031) = box27686_2_gram202_run0 :=
  box27686_2_gram202_run0_eq

def box27686_2_gram202 : Tree 12 := .close 13 0x40a884a780a4a0948493a983807387a1a471a371437187417031
private theorem box27686_2_gram202_checked : box27686_2_gram202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram200_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram202_run (by decide +kernel)

def box27686_2_gram200 : Tree 12 := .split 44 0x97a387a38493a341a49098408493a98380738471a3418041a490984087a38493a983a3418041a49098408493a9839840849380918471984084a7879384939871a940974080739741a041403187a3a0739143a37143717031 1 7 (-97657554191197) box27686_2_gram201 box27686_2_gram202
private theorem box27686_2_gram200_checked : box27686_2_gram200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram199_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram200_run box27686_2_gram200_left_eq box27686_2_gram200_right_eq box27686_2_gram201_checked box27686_2_gram202_checked

private theorem box27686_2_gram203_run : box27686_2_gram199_right.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram199_right :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram199_right

private def box27686_2_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram199_right 0 0 1 7 (-97657554191197) false).map Grid.toRows)
private def box27686_2_gram203_left : Option (Grid 12) := box27686_2_gram203_leftRows.map Grid.ofRows
private theorem box27686_2_gram203_left_eq : splitChild? row27686Orientation.signs box27686_2_gram199_right 0 0 1 7 (-97657554191197) false = box27686_2_gram203_left := by decide +kernel

private def box27686_2_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram199_right 0 0 1 7 (-97657554191197) true).map Grid.toRows)
private def box27686_2_gram203_right : Option (Grid 12) := box27686_2_gram203_rightRows.map Grid.ofRows
private theorem box27686_2_gram203_right_eq : splitChild? row27686Orientation.signs box27686_2_gram199_right 0 0 1 7 (-97657554191197) true = box27686_2_gram203_right := by decide +kernel

private def box27686_2_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram203_left.bind (run row27686Orientation.signs 10 0xa094a983981080a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_2_gram204_run0 : Option (Grid 12) := box27686_2_gram204_run0Rows.map Grid.ofRows
private theorem box27686_2_gram204_run0_eq : (box27686_2_gram203_left.bind (run row27686Orientation.signs 10 0xa094a983981080a3a0739143a471a37143717031)) = box27686_2_gram204_run0 := by decide +kernel

private theorem box27686_2_gram204_run : box27686_2_gram203_left.bind (run row27686Orientation.signs 10 0xa094a983981080a3a0739143a471a37143717031) = box27686_2_gram204_run0 :=
  box27686_2_gram204_run0_eq

def box27686_2_gram204 : Tree 12 := .close 10 0xa094a983981080a3a0739143a471a37143717031
private theorem box27686_2_gram204_checked : box27686_2_gram204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram203_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram204_run (by decide +kernel)

private def box27686_2_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram203_right.bind (run row27686Orientation.signs 18 0x40a884a780a7a09487938493a9839740981087a380a3a0739143a471a371437197417031))).map Grid.toRows)
private def box27686_2_gram205_run0 : Option (Grid 12) := box27686_2_gram205_run0Rows.map Grid.ofRows
private theorem box27686_2_gram205_run0_eq : (box27686_2_gram203_right.bind (run row27686Orientation.signs 18 0x40a884a780a7a09487938493a9839740981087a380a3a0739143a471a371437197417031)) = box27686_2_gram205_run0 := by decide +kernel

private theorem box27686_2_gram205_run : box27686_2_gram203_right.bind (run row27686Orientation.signs 18 0x40a884a780a7a09487938493a9839740981087a380a3a0739143a471a371437197417031) = box27686_2_gram205_run0 :=
  box27686_2_gram205_run0_eq

def box27686_2_gram205 : Tree 12 := .close 18 0x40a884a780a7a09487938493a9839740981087a380a3a0739143a471a371437197417031
private theorem box27686_2_gram205_checked : box27686_2_gram205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram203_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram205_run (by decide +kernel)

def box27686_2_gram203 : Tree 12 := .split 0 0x0 1 7 (-97657554191197) box27686_2_gram204 box27686_2_gram205
private theorem box27686_2_gram203_checked : box27686_2_gram203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram199_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram203_run box27686_2_gram203_left_eq box27686_2_gram203_right_eq box27686_2_gram204_checked box27686_2_gram205_checked

def box27686_2_gram199 : Tree 12 := .split 1 0xa471 3 7 (-1872162220327) box27686_2_gram200 box27686_2_gram203
private theorem box27686_2_gram199_checked : box27686_2_gram199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram198_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram199_run box27686_2_gram199_left_eq box27686_2_gram199_right_eq box27686_2_gram200_checked box27686_2_gram203_checked

private theorem box27686_2_gram206_run : box27686_2_gram198_right.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram198_right :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram198_right

private def box27686_2_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram198_right 0 0 3 7 (-1872162220327) false).map Grid.toRows)
private def box27686_2_gram206_left : Option (Grid 12) := box27686_2_gram206_leftRows.map Grid.ofRows
private theorem box27686_2_gram206_left_eq : splitChild? row27686Orientation.signs box27686_2_gram198_right 0 0 3 7 (-1872162220327) false = box27686_2_gram206_left := by decide +kernel

private def box27686_2_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram198_right 0 0 3 7 (-1872162220327) true).map Grid.toRows)
private def box27686_2_gram206_right : Option (Grid 12) := box27686_2_gram206_rightRows.map Grid.ofRows
private theorem box27686_2_gram206_right_eq : splitChild? row27686Orientation.signs box27686_2_gram198_right 0 0 3 7 (-1872162220327) true = box27686_2_gram206_right := by decide +kernel

private def box27686_2_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram206_left.bind (run row27686Orientation.signs 13 0x84a787939871974097414031327087a375a39143a37143717031))).map Grid.toRows)
private def box27686_2_gram207_run0 : Option (Grid 12) := box27686_2_gram207_run0Rows.map Grid.ofRows
private theorem box27686_2_gram207_run0_eq : (box27686_2_gram206_left.bind (run row27686Orientation.signs 13 0x84a787939871974097414031327087a375a39143a37143717031)) = box27686_2_gram207_run0 := by decide +kernel

private theorem box27686_2_gram207_run : box27686_2_gram206_left.bind (run row27686Orientation.signs 13 0x84a787939871974097414031327087a375a39143a37143717031) = box27686_2_gram207_run0 :=
  box27686_2_gram207_run0_eq

private def box27686_2_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram207_run0 0 0 1 7 (-97657554191197) false).map Grid.toRows)
private def box27686_2_gram207_left : Option (Grid 12) := box27686_2_gram207_leftRows.map Grid.ofRows
private theorem box27686_2_gram207_left_eq : splitChild? row27686Orientation.signs box27686_2_gram207_run0 0 0 1 7 (-97657554191197) false = box27686_2_gram207_left := by decide +kernel

private def box27686_2_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram207_run0 0 0 1 7 (-97657554191197) true).map Grid.toRows)
private def box27686_2_gram207_right : Option (Grid 12) := box27686_2_gram207_rightRows.map Grid.ofRows
private theorem box27686_2_gram207_right_eq : splitChild? row27686Orientation.signs box27686_2_gram207_run0 0 0 1 7 (-97657554191197) true = box27686_2_gram207_right := by decide +kernel

private def box27686_2_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram207_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba32b732b781b398b198b375b265b2a3b193b7839873b5735273917353719740b398b79497a375a38793a983b7839873a2735371874140313270a9409840974087a38493a073807375a18471a37143717031))).map Grid.toRows)
private def box27686_2_gram208_run0 : Option (Grid 12) := box27686_2_gram208_run0Rows.map Grid.ofRows
private theorem box27686_2_gram208_run0_eq : (box27686_2_gram207_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba32b732b781b398b198b375b265b2a3b193b7839873b5735273917353719740b398b79497a375a38793a983b7839873a2735371874140313270a9409840974087a38493a073807375a18471a37143717031)) = box27686_2_gram208_run0 := by decide +kernel

private def box27686_2_gram208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram208_run0.bind (run row27686Orientation.signs 12 0x52b6b2a3b573ba32b732b781b398b198b375b265b2a3b193))).map Grid.toRows)
private def box27686_2_gram208_run32 : Option (Grid 12) := box27686_2_gram208_run32Rows.map Grid.ofRows
private theorem box27686_2_gram208_run32_eq : (box27686_2_gram208_run0.bind (run row27686Orientation.signs 12 0x52b6b2a3b573ba32b732b781b398b198b375b265b2a3b193)) = box27686_2_gram208_run32 := by decide +kernel

private theorem box27686_2_gram208_run : box27686_2_gram207_left.bind (run row27686Orientation.signs 44 0x52b6b2a3b573ba32b732b781b398b198b375b265b2a3b193b7839873b5735273917353719740b398b79497a375a38793a983b7839873a2735371874140313270a9409840974087a38493a073807375a18471a37143717031) = box27686_2_gram208_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x52b6b2a3b573ba32b732b781b398b198b375b265b2a3b193b7839873b5735273917353719740b398b79497a375a38793a983b7839873a2735371874140313270a9409840974087a38493a073807375a18471a37143717031 box27686_2_gram208_run0_eq (box27686_2_gram208_run32_eq)

def box27686_2_gram208 : Tree 12 := .close 44 0x52b6b2a3b573ba32b732b781b398b198b375b265b2a3b193b7839873b5735273917353719740b398b79497a375a38793a983b7839873a2735371874140313270a9409840974087a38493a073807375a18471a37143717031
private theorem box27686_2_gram208_checked : box27686_2_gram208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram207_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram208_run (by decide +kernel)

private def box27686_2_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram207_right.bind (run row27686Orientation.signs 32 0x70627691609196b861a5a621862161a5a27382732173a6219140321061a587939873a27391732173a6536352974063203210527321736052503140313270984087a3849352738073507375a18471a371537143717031))).map Grid.toRows)
private def box27686_2_gram209_run0 : Option (Grid 12) := box27686_2_gram209_run0Rows.map Grid.ofRows
private theorem box27686_2_gram209_run0_eq : (box27686_2_gram207_right.bind (run row27686Orientation.signs 32 0x70627691609196b861a5a621862161a5a27382732173a6219140321061a587939873a27391732173a6536352974063203210527321736052503140313270984087a3849352738073507375a18471a371537143717031)) = box27686_2_gram209_run0 := by decide +kernel

private def box27686_2_gram209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram209_run0.bind (run row27686Orientation.signs 11 0x70627691609196b861a5a621862161a5a27382732173))).map Grid.toRows)
private def box27686_2_gram209_run32 : Option (Grid 12) := box27686_2_gram209_run32Rows.map Grid.ofRows
private theorem box27686_2_gram209_run32_eq : (box27686_2_gram209_run0.bind (run row27686Orientation.signs 11 0x70627691609196b861a5a621862161a5a27382732173)) = box27686_2_gram209_run32 := by decide +kernel

private theorem box27686_2_gram209_run : box27686_2_gram207_right.bind (run row27686Orientation.signs 43 0x70627691609196b861a5a621862161a5a27382732173a6219140321061a587939873a27391732173a6536352974063203210527321736052503140313270984087a3849352738073507375a18471a371537143717031) = box27686_2_gram209_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x70627691609196b861a5a621862161a5a27382732173a6219140321061a587939873a27391732173a6536352974063203210527321736052503140313270984087a3849352738073507375a18471a371537143717031 box27686_2_gram209_run0_eq (box27686_2_gram209_run32_eq)

def box27686_2_gram209 : Tree 12 := .close 43 0x70627691609196b861a5a621862161a5a27382732173a6219140321061a587939873a27391732173a6536352974063203210527321736052503140313270984087a3849352738073507375a18471a371537143717031
private theorem box27686_2_gram209_checked : box27686_2_gram209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram207_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram209_run (by decide +kernel)

def box27686_2_gram207 : Tree 12 := .split 13 0x84a787939871974097414031327087a375a39143a37143717031 1 7 (-97657554191197) box27686_2_gram208 box27686_2_gram209
private theorem box27686_2_gram207_checked : box27686_2_gram207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram206_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram207_run box27686_2_gram207_left_eq box27686_2_gram207_right_eq box27686_2_gram208_checked box27686_2_gram209_checked

private theorem box27686_2_gram210_run : box27686_2_gram206_right.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram206_right :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram206_right

private def box27686_2_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram206_right 0 0 1 7 (-97657554191197) false).map Grid.toRows)
private def box27686_2_gram210_left : Option (Grid 12) := box27686_2_gram210_leftRows.map Grid.ofRows
private theorem box27686_2_gram210_left_eq : splitChild? row27686Orientation.signs box27686_2_gram206_right 0 0 1 7 (-97657554191197) false = box27686_2_gram210_left := by decide +kernel

private def box27686_2_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram206_right 0 0 1 7 (-97657554191197) true).map Grid.toRows)
private def box27686_2_gram210_right : Option (Grid 12) := box27686_2_gram210_rightRows.map Grid.ofRows
private theorem box27686_2_gram210_right_eq : splitChild? row27686Orientation.signs box27686_2_gram206_right 0 0 1 7 (-97657554191197) true = box27686_2_gram210_right := by decide +kernel

private def box27686_2_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram210_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b3a9a9b8b7a8b2a8ba32a940b2658793b5738273b398b7839873527390739740b398b79497a375a38793a9839873a27398715371a05140313270a940974087a3a0735073914375a1a471a371437197417031))).map Grid.toRows)
private def box27686_2_gram211_run0 : Option (Grid 12) := box27686_2_gram211_run0Rows.map Grid.ofRows
private theorem box27686_2_gram211_run0_eq : (box27686_2_gram210_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b3a9a9b8b7a8b2a8ba32a940b2658793b5738273b398b7839873527390739740b398b79497a375a38793a9839873a27398715371a05140313270a940974087a3a0735073914375a1a471a371437197417031)) = box27686_2_gram211_run0 := by decide +kernel

private def box27686_2_gram211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram211_run0.bind (run row27686Orientation.signs 15 0xb265b573b273b753b562b732b3a9a9b8b7a8b2a8ba32a940b2658793b573))).map Grid.toRows)
private def box27686_2_gram211_run32 : Option (Grid 12) := box27686_2_gram211_run32Rows.map Grid.ofRows
private theorem box27686_2_gram211_run32_eq : (box27686_2_gram211_run0.bind (run row27686Orientation.signs 15 0xb265b573b273b753b562b732b3a9a9b8b7a8b2a8ba32a940b2658793b573)) = box27686_2_gram211_run32 := by decide +kernel

private theorem box27686_2_gram211_run : box27686_2_gram210_left.bind (run row27686Orientation.signs 47 0xb265b573b273b753b562b732b3a9a9b8b7a8b2a8ba32a940b2658793b5738273b398b7839873527390739740b398b79497a375a38793a9839873a27398715371a05140313270a940974087a3a0735073914375a1a471a371437197417031) = box27686_2_gram211_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0xb265b573b273b753b562b732b3a9a9b8b7a8b2a8ba32a940b2658793b5738273b398b7839873527390739740b398b79497a375a38793a9839873a27398715371a05140313270a940974087a3a0735073914375a1a471a371437197417031 box27686_2_gram211_run0_eq (box27686_2_gram211_run32_eq)

def box27686_2_gram211 : Tree 12 := .close 47 0xb265b573b273b753b562b732b3a9a9b8b7a8b2a8ba32a940b2658793b5738273b398b7839873527390739740b398b79497a375a38793a9839873a27398715371a05140313270a940974087a3a0735073914375a1a471a371437197417031
private theorem box27686_2_gram211_checked : box27686_2_gram211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram210_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram211_run (by decide +kernel)

private def box27686_2_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram210_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a5a675a693637276919671862196b861a576a2a621862161a5a62161a595738273a621a94097a38793a983987391736152a051a9409840974084a787938493a27352732173807350739871537140313270974087a3a07375a1a471a3716371437197417031))).map Grid.toRows)
private def box27686_2_gram212_run0 : Option (Grid 12) := box27686_2_gram212_run0Rows.map Grid.ofRows
private theorem box27686_2_gram212_run0_eq : (box27686_2_gram210_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a5a675a693637276919671862196b861a576a2a621862161a5a62161a595738273a621a94097a38793a983987391736152a051a9409840974084a787938493a27352732173807350739871537140313270974087a3a07375a1a471a3716371437197417031)) = box27686_2_gram212_run0 := by decide +kernel

private def box27686_2_gram212_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram212_run0.bind (run row27686Orientation.signs 23 0x63b996b8b39898b696a5a675a693637276919671862196b861a576a2a621862161a5a62161a595738273a621a940))).map Grid.toRows)
private def box27686_2_gram212_run32 : Option (Grid 12) := box27686_2_gram212_run32Rows.map Grid.ofRows
private theorem box27686_2_gram212_run32_eq : (box27686_2_gram212_run0.bind (run row27686Orientation.signs 23 0x63b996b8b39898b696a5a675a693637276919671862196b861a576a2a621862161a5a62161a595738273a621a940)) = box27686_2_gram212_run32 := by decide +kernel

private theorem box27686_2_gram212_run : box27686_2_gram210_right.bind (run row27686Orientation.signs 55 0x63b996b8b39898b696a5a675a693637276919671862196b861a576a2a621862161a5a62161a595738273a621a94097a38793a983987391736152a051a9409840974084a787938493a27352732173807350739871537140313270974087a3a07375a1a471a3716371437197417031) = box27686_2_gram212_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x63b996b8b39898b696a5a675a693637276919671862196b861a576a2a621862161a5a62161a595738273a621a94097a38793a983987391736152a051a9409840974084a787938493a27352732173807350739871537140313270974087a3a07375a1a471a3716371437197417031 box27686_2_gram212_run0_eq (box27686_2_gram212_run32_eq)

def box27686_2_gram212 : Tree 12 := .close 55 0x63b996b8b39898b696a5a675a693637276919671862196b861a576a2a621862161a5a62161a595738273a621a94097a38793a983987391736152a051a9409840974084a787938493a27352732173807350739871537140313270974087a3a07375a1a471a3716371437197417031
private theorem box27686_2_gram212_checked : box27686_2_gram212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram210_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram212_run (by decide +kernel)

def box27686_2_gram210 : Tree 12 := .split 0 0x0 1 7 (-97657554191197) box27686_2_gram211 box27686_2_gram212
private theorem box27686_2_gram210_checked : box27686_2_gram210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram206_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram210_run box27686_2_gram210_left_eq box27686_2_gram210_right_eq box27686_2_gram211_checked box27686_2_gram212_checked

def box27686_2_gram206 : Tree 12 := .split 0 0x0 3 7 (-1872162220327) box27686_2_gram207 box27686_2_gram210
private theorem box27686_2_gram206_checked : box27686_2_gram206.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram198_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram206_run box27686_2_gram206_left_eq box27686_2_gram206_right_eq box27686_2_gram207_checked box27686_2_gram210_checked

def box27686_2_gram198 : Tree 12 := .split 6 0xa941954140319143a4714371 1 10 (133219048460435) box27686_2_gram199 box27686_2_gram206
theorem box27686_2_gram198_checked : box27686_2_gram198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram197_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram198_run box27686_2_gram198_left_eq box27686_2_gram198_right_eq box27686_2_gram199_checked box27686_2_gram206_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
