module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_22_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram521_left.bind (run row27686Orientation.signs 18 0x84936320605280918471983150318473527353714031327087a3914375a1a37143717031))).map Grid.toRows)
private def box27686_22_gram522_run0 : Option (Grid 12) := box27686_22_gram522_run0Rows.map Grid.ofRows
private theorem box27686_22_gram522_run0_eq : (box27686_22_gram521_left.bind (run row27686Orientation.signs 18 0x84936320605280918471983150318473527353714031327087a3914375a1a37143717031)) = box27686_22_gram522_run0 := by decide +kernel

private theorem box27686_22_gram522_run : box27686_22_gram521_left.bind (run row27686Orientation.signs 18 0x84936320605280918471983150318473527353714031327087a3914375a1a37143717031) = box27686_22_gram522_run0 :=
  box27686_22_gram522_run0_eq

private def box27686_22_gram522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram522_run0 0 0 1 10 (128174959840615) false).map Grid.toRows)
private def box27686_22_gram522_left : Option (Grid 12) := box27686_22_gram522_leftRows.map Grid.ofRows
private theorem box27686_22_gram522_left_eq : splitChild? row27686Orientation.signs box27686_22_gram522_run0 0 0 1 10 (128174959840615) false = box27686_22_gram522_left := by decide +kernel

private def box27686_22_gram522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram522_run0 0 0 1 10 (128174959840615) true).map Grid.toRows)
private def box27686_22_gram522_right : Option (Grid 12) := box27686_22_gram522_rightRows.map Grid.ofRows
private theorem box27686_22_gram522_right_eq : splitChild? row27686Orientation.signs box27686_22_gram522_run0 0 0 1 10 (128174959840615) true = box27686_22_gram522_right := by decide +kernel

private def box27686_22_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram522_left.bind (run row27686Orientation.signs 22 0x8471874181738471874184935273817353719741a041a9409840914087a380a38493a07375a1a471a3719840))).map Grid.toRows)
private def box27686_22_gram523_run0 : Option (Grid 12) := box27686_22_gram523_run0Rows.map Grid.ofRows
private theorem box27686_22_gram523_run0_eq : (box27686_22_gram522_left.bind (run row27686Orientation.signs 22 0x8471874181738471874184935273817353719741a041a9409840914087a380a38493a07375a1a471a3719840)) = box27686_22_gram523_run0 := by decide +kernel

private theorem box27686_22_gram523_run : box27686_22_gram522_left.bind (run row27686Orientation.signs 22 0x8471874181738471874184935273817353719741a041a9409840914087a380a38493a07375a1a471a3719840) = box27686_22_gram523_run0 :=
  box27686_22_gram523_run0_eq

private def box27686_22_gram523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram523_run0 0 0 3 7 (-11204271029347) false).map Grid.toRows)
private def box27686_22_gram523_left : Option (Grid 12) := box27686_22_gram523_leftRows.map Grid.ofRows
private theorem box27686_22_gram523_left_eq : splitChild? row27686Orientation.signs box27686_22_gram523_run0 0 0 3 7 (-11204271029347) false = box27686_22_gram523_left := by decide +kernel

private def box27686_22_gram523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram523_run0 0 0 3 7 (-11204271029347) true).map Grid.toRows)
private def box27686_22_gram523_right : Option (Grid 12) := box27686_22_gram523_rightRows.map Grid.ofRows
private theorem box27686_22_gram523_right_eq : splitChild? row27686Orientation.signs box27686_22_gram523_run0 0 0 3 7 (-11204271029347) true = box27686_22_gram523_right := by decide +kernel

private def box27686_22_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram523_left.bind (run row27686Orientation.signs 32 0xa691a6819681a961a6518621a6906190961086b960a996b861a5a675917498a390a3978398738273917381732173a65363526052763296a18741a0415031403186213270a940974061a5a675917497a387a382a390a38493a983a2738273527381732173a073a6536352a37153714371703132709840))).map Grid.toRows)
private def box27686_22_gram524_run0 : Option (Grid 12) := box27686_22_gram524_run0Rows.map Grid.ofRows
private theorem box27686_22_gram524_run0_eq : (box27686_22_gram523_left.bind (run row27686Orientation.signs 32 0xa691a6819681a961a6518621a6906190961086b960a996b861a5a675917498a390a3978398738273917381732173a65363526052763296a18741a0415031403186213270a940974061a5a675917497a387a382a390a38493a983a2738273527381732173a073a6536352a37153714371703132709840)) = box27686_22_gram524_run0 := by decide +kernel

private def box27686_22_gram524_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram524_run0.bind (run row27686Orientation.signs 27 0xa691a6819681a961a6518621a6906190961086b960a996b861a5a675917498a390a3978398738273917381732173a653635260527632))).map Grid.toRows)
private def box27686_22_gram524_run32 : Option (Grid 12) := box27686_22_gram524_run32Rows.map Grid.ofRows
private theorem box27686_22_gram524_run32_eq : (box27686_22_gram524_run0.bind (run row27686Orientation.signs 27 0xa691a6819681a961a6518621a6906190961086b960a996b861a5a675917498a390a3978398738273917381732173a653635260527632)) = box27686_22_gram524_run32 := by decide +kernel

private theorem box27686_22_gram524_run : box27686_22_gram523_left.bind (run row27686Orientation.signs 59 0xa691a6819681a961a6518621a6906190961086b960a996b861a5a675917498a390a3978398738273917381732173a65363526052763296a18741a0415031403186213270a940974061a5a675917497a387a382a390a38493a983a2738273527381732173a073a6536352a37153714371703132709840) = box27686_22_gram524_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0xa691a6819681a961a6518621a6906190961086b960a996b861a5a675917498a390a3978398738273917381732173a65363526052763296a18741a0415031403186213270a940974061a5a675917497a387a382a390a38493a983a2738273527381732173a073a6536352a37153714371703132709840 box27686_22_gram524_run0_eq (box27686_22_gram524_run32_eq)

def box27686_22_gram524 : Tree 12 := .close 59 0xa691a6819681a961a6518621a6906190961086b960a996b861a5a675917498a390a3978398738273917381732173a65363526052763296a18741a0415031403186213270a940974061a5a675917497a387a382a390a38493a983a2738273527381732173a073a6536352a37153714371703132709840
private theorem box27686_22_gram524_checked : box27686_22_gram524.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram523_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram524_run (by decide +kernel)

private def box27686_22_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram523_right.bind (run row27686Orientation.signs 32 0xa961a651a6906190961060a996b861a5a675917498a397839873a65363526052763286213270a940974061a587a382a390a3a983a2738273527381732173a0735073a6536352a371703132709840))).map Grid.toRows)
private def box27686_22_gram525_run0 : Option (Grid 12) := box27686_22_gram525_run0Rows.map Grid.ofRows
private theorem box27686_22_gram525_run0_eq : (box27686_22_gram523_right.bind (run row27686Orientation.signs 32 0xa961a651a6906190961060a996b861a5a675917498a397839873a65363526052763286213270a940974061a587a382a390a3a983a2738273527381732173a0735073a6536352a371703132709840)) = box27686_22_gram525_run0 := by decide +kernel

private def box27686_22_gram525_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram525_run0.bind (run row27686Orientation.signs 7 0xa961a651a6906190961060a996b8))).map Grid.toRows)
private def box27686_22_gram525_run32 : Option (Grid 12) := box27686_22_gram525_run32Rows.map Grid.ofRows
private theorem box27686_22_gram525_run32_eq : (box27686_22_gram525_run0.bind (run row27686Orientation.signs 7 0xa961a651a6906190961060a996b8)) = box27686_22_gram525_run32 := by decide +kernel

private theorem box27686_22_gram525_run : box27686_22_gram523_right.bind (run row27686Orientation.signs 39 0xa961a651a6906190961060a996b861a5a675917498a397839873a65363526052763286213270a940974061a587a382a390a3a983a2738273527381732173a0735073a6536352a371703132709840) = box27686_22_gram525_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xa961a651a6906190961060a996b861a5a675917498a397839873a65363526052763286213270a940974061a587a382a390a3a983a2738273527381732173a0735073a6536352a371703132709840 box27686_22_gram525_run0_eq (box27686_22_gram525_run32_eq)

def box27686_22_gram525 : Tree 12 := .close 39 0xa961a651a6906190961060a996b861a5a675917498a397839873a65363526052763286213270a940974061a587a382a390a3a983a2738273527381732173a0735073a6536352a371703132709840
private theorem box27686_22_gram525_checked : box27686_22_gram525.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram523_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram525_run (by decide +kernel)

def box27686_22_gram523 : Tree 12 := .split 22 0x8471874181738471874184935273817353719741a041a9409840914087a380a38493a07375a1a471a3719840 3 7 (-11204271029347) box27686_22_gram524 box27686_22_gram525
private theorem box27686_22_gram523_checked : box27686_22_gram523.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram522_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram523_run box27686_22_gram523_left_eq box27686_22_gram523_right_eq box27686_22_gram524_checked box27686_22_gram525_checked

private def box27686_22_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram522_right.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_22_gram526_run0 : Option (Grid 12) := box27686_22_gram526_run0Rows.map Grid.ofRows
private theorem box27686_22_gram526_run0_eq : (box27686_22_gram522_right.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_22_gram526_run0 := by decide +kernel

private theorem box27686_22_gram526_run : box27686_22_gram522_right.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_22_gram526_run0 :=
  box27686_22_gram526_run0_eq

private def box27686_22_gram526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram526_run0 0 0 3 7 (-11204271029347) false).map Grid.toRows)
private def box27686_22_gram526_left : Option (Grid 12) := box27686_22_gram526_leftRows.map Grid.ofRows
private theorem box27686_22_gram526_left_eq : splitChild? row27686Orientation.signs box27686_22_gram526_run0 0 0 3 7 (-11204271029347) false = box27686_22_gram526_left := by decide +kernel

private def box27686_22_gram526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram526_run0 0 0 3 7 (-11204271029347) true).map Grid.toRows)
private def box27686_22_gram526_right : Option (Grid 12) := box27686_22_gram526_rightRows.map Grid.ofRows
private theorem box27686_22_gram526_right_eq : splitChild? row27686Orientation.signs box27686_22_gram526_run0 0 0 3 7 (-11204271029347) true = box27686_22_gram526_right := by decide +kernel

private def box27686_22_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram526_left.bind (run row27686Orientation.signs 32 0x2173527360527632321061a5a67590a3a983987352732173a6536352503198409740321090a38493a98352732173807350735371a041973140313270a94087a375a3a0739143a371437170319840))).map Grid.toRows)
private def box27686_22_gram527_run0 : Option (Grid 12) := box27686_22_gram527_run0Rows.map Grid.ofRows
private theorem box27686_22_gram527_run0_eq : (box27686_22_gram526_left.bind (run row27686Orientation.signs 32 0x2173527360527632321061a5a67590a3a983987352732173a6536352503198409740321090a38493a98352732173807350735371a041973140313270a94087a375a3a0739143a371437170319840)) = box27686_22_gram527_run0 := by decide +kernel

private def box27686_22_gram527_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram527_run0.bind (run row27686Orientation.signs 7 0x2173527360527632321061a5a675))).map Grid.toRows)
private def box27686_22_gram527_run32 : Option (Grid 12) := box27686_22_gram527_run32Rows.map Grid.ofRows
private theorem box27686_22_gram527_run32_eq : (box27686_22_gram527_run0.bind (run row27686Orientation.signs 7 0x2173527360527632321061a5a675)) = box27686_22_gram527_run32 := by decide +kernel

private theorem box27686_22_gram527_run : box27686_22_gram526_left.bind (run row27686Orientation.signs 39 0x2173527360527632321061a5a67590a3a983987352732173a6536352503198409740321090a38493a98352732173807350735371a041973140313270a94087a375a3a0739143a371437170319840) = box27686_22_gram527_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x2173527360527632321061a5a67590a3a983987352732173a6536352503198409740321090a38493a98352732173807350735371a041973140313270a94087a375a3a0739143a371437170319840 box27686_22_gram527_run0_eq (box27686_22_gram527_run32_eq)

private def box27686_22_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram527_run32 0 0 1 7 (-88244241726804) false).map Grid.toRows)
private def box27686_22_gram527_left : Option (Grid 12) := box27686_22_gram527_leftRows.map Grid.ofRows
private theorem box27686_22_gram527_left_eq : splitChild? row27686Orientation.signs box27686_22_gram527_run32 0 0 1 7 (-88244241726804) false = box27686_22_gram527_left := by decide +kernel

private def box27686_22_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram527_run32 0 0 1 7 (-88244241726804) true).map Grid.toRows)
private def box27686_22_gram527_right : Option (Grid 12) := box27686_22_gram527_rightRows.map Grid.ofRows
private theorem box27686_22_gram527_right_eq : splitChild? row27686Orientation.signs box27686_22_gram527_run32 0 0 1 7 (-88244241726804) true = box27686_22_gram527_right := by decide +kernel

private def box27686_22_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram527_left.bind (run row27686Orientation.signs 32 0x429696a564a5a695a685926592a3a693967395738573527376929562635276328571547153718741962192a03270a94097409140961086b942a761a597a387a396a375a392a390a38493a983a27352732173a073a6539143635275a1a471a371637153714371703196103210))).map Grid.toRows)
private def box27686_22_gram528_run0 : Option (Grid 12) := box27686_22_gram528_run0Rows.map Grid.ofRows
private theorem box27686_22_gram528_run0_eq : (box27686_22_gram527_left.bind (run row27686Orientation.signs 32 0x429696a564a5a695a685926592a3a693967395738573527376929562635276328571547153718741962192a03270a94097409140961086b942a761a597a387a396a375a392a390a38493a983a27352732173a073a6539143635275a1a471a371637153714371703196103210)) = box27686_22_gram528_run0 := by decide +kernel

private def box27686_22_gram528_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram528_run0.bind (run row27686Orientation.signs 22 0x429696a564a5a695a685926592a3a693967395738573527376929562635276328571547153718741962192a0))).map Grid.toRows)
private def box27686_22_gram528_run32 : Option (Grid 12) := box27686_22_gram528_run32Rows.map Grid.ofRows
private theorem box27686_22_gram528_run32_eq : (box27686_22_gram528_run0.bind (run row27686Orientation.signs 22 0x429696a564a5a695a685926592a3a693967395738573527376929562635276328571547153718741962192a0)) = box27686_22_gram528_run32 := by decide +kernel

private theorem box27686_22_gram528_run : box27686_22_gram527_left.bind (run row27686Orientation.signs 54 0x429696a564a5a695a685926592a3a693967395738573527376929562635276328571547153718741962192a03270a94097409140961086b942a761a597a387a396a375a392a390a38493a983a27352732173a073a6539143635275a1a471a371637153714371703196103210) = box27686_22_gram528_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x429696a564a5a695a685926592a3a693967395738573527376929562635276328571547153718741962192a03270a94097409140961086b942a761a597a387a396a375a392a390a38493a983a27352732173a073a6539143635275a1a471a371637153714371703196103210 box27686_22_gram528_run0_eq (box27686_22_gram528_run32_eq)

def box27686_22_gram528 : Tree 12 := .close 54 0x429696a564a5a695a685926592a3a693967395738573527376929562635276328571547153718741962192a03270a94097409140961086b942a761a597a387a396a375a392a390a38493a983a27352732173a073a6539143635275a1a471a371637153714371703196103210
private theorem box27686_22_gram528_checked : box27686_22_gram528.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram527_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram528_run (by decide +kernel)

private def box27686_22_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram527_right.bind (run row27686Orientation.signs 23 0x529696a5a67592a3a693527395626352a9409610321075a392a3a9839573a2735273217375a1a471a37163715371))).map Grid.toRows)
private def box27686_22_gram529_run0 : Option (Grid 12) := box27686_22_gram529_run0Rows.map Grid.ofRows
private theorem box27686_22_gram529_run0_eq : (box27686_22_gram527_right.bind (run row27686Orientation.signs 23 0x529696a5a67592a3a693527395626352a9409610321075a392a3a9839573a2735273217375a1a471a37163715371)) = box27686_22_gram529_run0 := by decide +kernel

private theorem box27686_22_gram529_run : box27686_22_gram527_right.bind (run row27686Orientation.signs 23 0x529696a5a67592a3a693527395626352a9409610321075a392a3a9839573a2735273217375a1a471a37163715371) = box27686_22_gram529_run0 :=
  box27686_22_gram529_run0_eq

def box27686_22_gram529 : Tree 12 := .close 23 0x529696a5a67592a3a693527395626352a9409610321075a392a3a9839573a2735273217375a1a471a37163715371
private theorem box27686_22_gram529_checked : box27686_22_gram529.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram527_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram529_run (by decide +kernel)

def box27686_22_gram527 : Tree 12 := .split 39 0x2173527360527632321061a5a67590a3a983987352732173a6536352503198409740321090a38493a98352732173807350735371a041973140313270a94087a375a3a0739143a371437170319840 1 7 (-88244241726804) box27686_22_gram528 box27686_22_gram529
private theorem box27686_22_gram527_checked : box27686_22_gram527.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram526_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram527_run box27686_22_gram527_left_eq box27686_22_gram527_right_eq box27686_22_gram528_checked box27686_22_gram529_checked

private def box27686_22_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram526_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a597a3a983a2732173a653765363526052637153713270a9409840914075a384935273a0738073a3719731703132709840))).map Grid.toRows)
private def box27686_22_gram530_run0 : Option (Grid 12) := box27686_22_gram530_run0Rows.map Grid.ofRows
private theorem box27686_22_gram530_run0_eq : (box27686_22_gram526_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a597a3a983a2732173a653765363526052637153713270a9409840914075a384935273a0738073a3719731703132709840)) = box27686_22_gram530_run0 := by decide +kernel

private def box27686_22_gram530_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram530_run0.bind (run row27686Orientation.signs 5 0x61a5a62161a5a62161a5))).map Grid.toRows)
private def box27686_22_gram530_run32 : Option (Grid 12) := box27686_22_gram530_run32Rows.map Grid.ofRows
private theorem box27686_22_gram530_run32_eq : (box27686_22_gram530_run0.bind (run row27686Orientation.signs 5 0x61a5a62161a5a62161a5)) = box27686_22_gram530_run32 := by decide +kernel

private theorem box27686_22_gram530_run : box27686_22_gram526_right.bind (run row27686Orientation.signs 37 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a597a3a983a2732173a653765363526052637153713270a9409840914075a384935273a0738073a3719731703132709840) = box27686_22_gram530_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a597a3a983a2732173a653765363526052637153713270a9409840914075a384935273a0738073a3719731703132709840 box27686_22_gram530_run0_eq (box27686_22_gram530_run32_eq)

private def box27686_22_gram530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram530_run32 0 0 1 7 (-88244241726804) false).map Grid.toRows)
private def box27686_22_gram530_left : Option (Grid 12) := box27686_22_gram530_leftRows.map Grid.ofRows
private theorem box27686_22_gram530_left_eq : splitChild? row27686Orientation.signs box27686_22_gram530_run32 0 0 1 7 (-88244241726804) false = box27686_22_gram530_left := by decide +kernel

private def box27686_22_gram530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram530_run32 0 0 1 7 (-88244241726804) true).map Grid.toRows)
private def box27686_22_gram530_right : Option (Grid 12) := box27686_22_gram530_rightRows.map Grid.ofRows
private theorem box27686_22_gram530_right_eq : splitChild? row27686Orientation.signs box27686_22_gram530_run32 0 0 1 7 (-88244241726804) true = box27686_22_gram530_right := by decide +kernel

private def box27686_22_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram530_left.bind (run row27686Orientation.signs 25 0x529696a5a67575a392a3a6936352763295713270a94097409610a98395735273a073914375a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_22_gram531_run0 : Option (Grid 12) := box27686_22_gram531_run0Rows.map Grid.ofRows
private theorem box27686_22_gram531_run0_eq : (box27686_22_gram530_left.bind (run row27686Orientation.signs 25 0x529696a5a67575a392a3a6936352763295713270a94097409610a98395735273a073914375a1a471a3716371537143717031)) = box27686_22_gram531_run0 := by decide +kernel

private theorem box27686_22_gram531_run : box27686_22_gram530_left.bind (run row27686Orientation.signs 25 0x529696a5a67575a392a3a6936352763295713270a94097409610a98395735273a073914375a1a471a3716371537143717031) = box27686_22_gram531_run0 :=
  box27686_22_gram531_run0_eq

def box27686_22_gram531 : Tree 12 := .close 25 0x529696a5a67575a392a3a6936352763295713270a94097409610a98395735273a073914375a1a471a3716371537143717031
private theorem box27686_22_gram531_checked : box27686_22_gram531.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram530_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram531_run (by decide +kernel)

private def box27686_22_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram530_right.bind (run row27686Orientation.signs 30 0x529696a5a67592a3a693a27352739543956263525471537192a03270a94075a392a390a3a983a2735273a07375a19671a471a3716371537143717031))).map Grid.toRows)
private def box27686_22_gram532_run0 : Option (Grid 12) := box27686_22_gram532_run0Rows.map Grid.ofRows
private theorem box27686_22_gram532_run0_eq : (box27686_22_gram530_right.bind (run row27686Orientation.signs 30 0x529696a5a67592a3a693a27352739543956263525471537192a03270a94075a392a390a3a983a2735273a07375a19671a471a3716371537143717031)) = box27686_22_gram532_run0 := by decide +kernel

private theorem box27686_22_gram532_run : box27686_22_gram530_right.bind (run row27686Orientation.signs 30 0x529696a5a67592a3a693a27352739543956263525471537192a03270a94075a392a390a3a983a2735273a07375a19671a471a3716371537143717031) = box27686_22_gram532_run0 :=
  box27686_22_gram532_run0_eq

def box27686_22_gram532 : Tree 12 := .close 30 0x529696a5a67592a3a693a27352739543956263525471537192a03270a94075a392a390a3a983a2735273a07375a19671a471a3716371537143717031
private theorem box27686_22_gram532_checked : box27686_22_gram532.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram530_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram532_run (by decide +kernel)

def box27686_22_gram530 : Tree 12 := .split 37 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a597a3a983a2732173a653765363526052637153713270a9409840914075a384935273a0738073a3719731703132709840 1 7 (-88244241726804) box27686_22_gram531 box27686_22_gram532
private theorem box27686_22_gram530_checked : box27686_22_gram530.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram526_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram530_run box27686_22_gram530_left_eq box27686_22_gram530_right_eq box27686_22_gram531_checked box27686_22_gram532_checked

def box27686_22_gram526 : Tree 12 := .split 2 0x75a1a471 3 7 (-11204271029347) box27686_22_gram527 box27686_22_gram530
private theorem box27686_22_gram526_checked : box27686_22_gram526.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram522_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram526_run box27686_22_gram526_left_eq box27686_22_gram526_right_eq box27686_22_gram527_checked box27686_22_gram530_checked

def box27686_22_gram522 : Tree 12 := .split 18 0x84936320605280918471983150318473527353714031327087a3914375a1a37143717031 1 10 (128174959840615) box27686_22_gram523 box27686_22_gram526
theorem box27686_22_gram522_checked : box27686_22_gram522.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram521_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram522_run box27686_22_gram522_left_eq box27686_22_gram522_right_eq box27686_22_gram523_checked box27686_22_gram526_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
