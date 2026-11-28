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
private theorem box27686_24_gram581_run : box27686_24_gram561_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram561_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram561_right

private def box27686_24_gram581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram561_right 0 0 1 7 (-83406183512807) false).map Grid.toRows)
private def box27686_24_gram581_left : Option (Grid 12) := box27686_24_gram581_leftRows.map Grid.ofRows
private theorem box27686_24_gram581_left_eq : splitChild? row27686Orientation.signs box27686_24_gram561_right 0 0 1 7 (-83406183512807) false = box27686_24_gram581_left := by decide +kernel

private def box27686_24_gram581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram561_right 0 0 1 7 (-83406183512807) true).map Grid.toRows)
private def box27686_24_gram581_right : Option (Grid 12) := box27686_24_gram581_rightRows.map Grid.ofRows
private theorem box27686_24_gram581_right_eq : splitChild? row27686Orientation.signs box27686_24_gram561_right 0 0 1 7 (-83406183512807) true = box27686_24_gram581_right := by decide +kernel

private def box27686_24_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram581_left.bind (run row27686Orientation.signs 5 0x40313270537143717031))).map Grid.toRows)
private def box27686_24_gram582_run0 : Option (Grid 12) := box27686_24_gram582_run0Rows.map Grid.ofRows
private theorem box27686_24_gram582_run0_eq : (box27686_24_gram581_left.bind (run row27686Orientation.signs 5 0x40313270537143717031)) = box27686_24_gram582_run0 := by decide +kernel

private theorem box27686_24_gram582_run : box27686_24_gram581_left.bind (run row27686Orientation.signs 5 0x40313270537143717031) = box27686_24_gram582_run0 :=
  box27686_24_gram582_run0_eq

private def box27686_24_gram582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram582_run0 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram582_left : Option (Grid 12) := box27686_24_gram582_leftRows.map Grid.ofRows
private theorem box27686_24_gram582_left_eq : splitChild? row27686Orientation.signs box27686_24_gram582_run0 0 0 1 10 (128860601135484) false = box27686_24_gram582_left := by decide +kernel

private def box27686_24_gram582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram582_run0 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram582_right : Option (Grid 12) := box27686_24_gram582_rightRows.map Grid.ofRows
private theorem box27686_24_gram582_right_eq : splitChild? row27686Orientation.signs box27686_24_gram582_run0 0 0 1 10 (128860601135484) true = box27686_24_gram582_right := by decide +kernel

private def box27686_24_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram582_left.bind (run row27686Orientation.signs 23 0x8493a94098406320527381738073605284715371a04184a787a35273a07350739853954387a175a154a1a471a371))).map Grid.toRows)
private def box27686_24_gram583_run0 : Option (Grid 12) := box27686_24_gram583_run0Rows.map Grid.ofRows
private theorem box27686_24_gram583_run0_eq : (box27686_24_gram582_left.bind (run row27686Orientation.signs 23 0x8493a94098406320527381738073605284715371a04184a787a35273a07350739853954387a175a154a1a471a371)) = box27686_24_gram583_run0 := by decide +kernel

private theorem box27686_24_gram583_run : box27686_24_gram582_left.bind (run row27686Orientation.signs 23 0x8493a94098406320527381738073605284715371a04184a787a35273a07350739853954387a175a154a1a471a371) = box27686_24_gram583_run0 :=
  box27686_24_gram583_run0_eq

private def box27686_24_gram583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram583_run0 0 0 3 7 (-10290783233313) false).map Grid.toRows)
private def box27686_24_gram583_left : Option (Grid 12) := box27686_24_gram583_leftRows.map Grid.ofRows
private theorem box27686_24_gram583_left_eq : splitChild? row27686Orientation.signs box27686_24_gram583_run0 0 0 3 7 (-10290783233313) false = box27686_24_gram583_left := by decide +kernel

private def box27686_24_gram583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram583_run0 0 0 3 7 (-10290783233313) true).map Grid.toRows)
private def box27686_24_gram583_right : Option (Grid 12) := box27686_24_gram583_rightRows.map Grid.ofRows
private theorem box27686_24_gram583_right_eq : splitChild? row27686Orientation.signs box27686_24_gram583_run0 0 0 3 7 (-10290783233313) true = box27686_24_gram583_right := by decide +kernel

private def box27686_24_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram583_left.bind (run row27686Orientation.signs 32 0xa691a6819681a961a6518621a690619086b960a996b861a5a67596a3a65363526052763296a1862186b963b996b8b39861a591749783987382735273917381732173a653635296a18741a0415031403186213270a940974061a5a675917497a387a390a38493a9838273527381732173a073a6536352a371537143718741703132709840))).map Grid.toRows)
private def box27686_24_gram584_run0 : Option (Grid 12) := box27686_24_gram584_run0Rows.map Grid.ofRows
private theorem box27686_24_gram584_run0_eq : (box27686_24_gram583_left.bind (run row27686Orientation.signs 32 0xa691a6819681a961a6518621a690619086b960a996b861a5a67596a3a65363526052763296a1862186b963b996b8b39861a591749783987382735273917381732173a653635296a18741a0415031403186213270a940974061a5a675917497a387a390a38493a9838273527381732173a073a6536352a371537143718741703132709840)) = box27686_24_gram584_run0 := by decide +kernel

private def box27686_24_gram584_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram584_run0.bind (run row27686Orientation.signs 32 0xa691a6819681a961a6518621a690619086b960a996b861a5a67596a3a65363526052763296a1862186b963b996b8b39861a591749783987382735273917381732173a653))).map Grid.toRows)
private def box27686_24_gram584_run32 : Option (Grid 12) := box27686_24_gram584_run32Rows.map Grid.ofRows
private theorem box27686_24_gram584_run32_eq : (box27686_24_gram584_run0.bind (run row27686Orientation.signs 32 0xa691a6819681a961a6518621a690619086b960a996b861a5a67596a3a65363526052763296a1862186b963b996b8b39861a591749783987382735273917381732173a653)) = box27686_24_gram584_run32 := by decide +kernel

private def box27686_24_gram584_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram584_run32.bind (run row27686Orientation.signs 2 0xa691a681))).map Grid.toRows)
private def box27686_24_gram584_run64 : Option (Grid 12) := box27686_24_gram584_run64Rows.map Grid.ofRows
private theorem box27686_24_gram584_run64_eq : (box27686_24_gram584_run32.bind (run row27686Orientation.signs 2 0xa691a681)) = box27686_24_gram584_run64 := by decide +kernel

private theorem box27686_24_gram584_run : box27686_24_gram583_left.bind (run row27686Orientation.signs 66 0xa691a6819681a961a6518621a690619086b960a996b861a5a67596a3a65363526052763296a1862186b963b996b8b39861a591749783987382735273917381732173a653635296a18741a0415031403186213270a940974061a5a675917497a387a390a38493a9838273527381732173a073a6536352a371537143718741703132709840) = box27686_24_gram584_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0xa691a6819681a961a6518621a690619086b960a996b861a5a67596a3a65363526052763296a1862186b963b996b8b39861a591749783987382735273917381732173a653635296a18741a0415031403186213270a940974061a5a675917497a387a390a38493a9838273527381732173a073a6536352a371537143718741703132709840 box27686_24_gram584_run0_eq (run_from_eq row27686Orientation.signs 32 2 0xa691a6819681a961a6518621a690619086b960a996b861a5a67596a3a65363526052763296a1862186b963b996b8b39861a591749783987382735273917381732173a653 box27686_24_gram584_run32_eq (box27686_24_gram584_run64_eq))

def box27686_24_gram584 : Tree 12 := .close 66 0xa691a6819681a961a6518621a690619086b960a996b861a5a67596a3a65363526052763296a1862186b963b996b8b39861a591749783987382735273917381732173a653635296a18741a0415031403186213270a940974061a5a675917497a387a390a38493a9838273527381732173a073a6536352a371537143718741703132709840
private theorem box27686_24_gram584_checked : box27686_24_gram584.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram583_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram584_run (by decide +kernel)

private def box27686_24_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram583_right.bind (run row27686Orientation.signs 32 0x92659574967397537692956263529671973163b996b8b398917498a392a397839873527386213270a940974061a597a387a382a390a3a983a273827381732173a073a65376536352a3716371874170313270))).map Grid.toRows)
private def box27686_24_gram585_run0 : Option (Grid 12) := box27686_24_gram585_run0Rows.map Grid.ofRows
private theorem box27686_24_gram585_run0_eq : (box27686_24_gram583_right.bind (run row27686Orientation.signs 32 0x92659574967397537692956263529671973163b996b8b398917498a392a397839873527386213270a940974061a597a387a382a390a3a983a273827381732173a073a65376536352a3716371874170313270)) = box27686_24_gram585_run0 := by decide +kernel

private def box27686_24_gram585_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram585_run0.bind (run row27686Orientation.signs 9 0x926595749673975376929562635296719731))).map Grid.toRows)
private def box27686_24_gram585_run32 : Option (Grid 12) := box27686_24_gram585_run32Rows.map Grid.ofRows
private theorem box27686_24_gram585_run32_eq : (box27686_24_gram585_run0.bind (run row27686Orientation.signs 9 0x926595749673975376929562635296719731)) = box27686_24_gram585_run32 := by decide +kernel

private theorem box27686_24_gram585_run : box27686_24_gram583_right.bind (run row27686Orientation.signs 41 0x92659574967397537692956263529671973163b996b8b398917498a392a397839873527386213270a940974061a597a387a382a390a3a983a273827381732173a073a65376536352a3716371874170313270) = box27686_24_gram585_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x92659574967397537692956263529671973163b996b8b398917498a392a397839873527386213270a940974061a597a387a382a390a3a983a273827381732173a073a65376536352a3716371874170313270 box27686_24_gram585_run0_eq (box27686_24_gram585_run32_eq)

def box27686_24_gram585 : Tree 12 := .close 41 0x92659574967397537692956263529671973163b996b8b398917498a392a397839873527386213270a940974061a597a387a382a390a3a983a273827381732173a073a65376536352a3716371874170313270
private theorem box27686_24_gram585_checked : box27686_24_gram585.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram583_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram585_run (by decide +kernel)

def box27686_24_gram583 : Tree 12 := .split 23 0x8493a94098406320527381738073605284715371a04184a787a35273a07350739853954387a175a154a1a471a371 3 7 (-10290783233313) box27686_24_gram584 box27686_24_gram585
private theorem box27686_24_gram583_checked : box27686_24_gram583.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram582_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram583_run box27686_24_gram583_left_eq box27686_24_gram583_right_eq box27686_24_gram584_checked box27686_24_gram585_checked

private def box27686_24_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram582_right.bind (run row27686Orientation.signs 13 0x6320985395436052857187a35273507387a175a154a1a471a371))).map Grid.toRows)
private def box27686_24_gram586_run0 : Option (Grid 12) := box27686_24_gram586_run0Rows.map Grid.ofRows
private theorem box27686_24_gram586_run0_eq : (box27686_24_gram582_right.bind (run row27686Orientation.signs 13 0x6320985395436052857187a35273507387a175a154a1a471a371)) = box27686_24_gram586_run0 := by decide +kernel

private theorem box27686_24_gram586_run : box27686_24_gram582_right.bind (run row27686Orientation.signs 13 0x6320985395436052857187a35273507387a175a154a1a471a371) = box27686_24_gram586_run0 :=
  box27686_24_gram586_run0_eq

private def box27686_24_gram586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram586_run0 0 0 3 7 (-10290783233313) false).map Grid.toRows)
private def box27686_24_gram586_left : Option (Grid 12) := box27686_24_gram586_leftRows.map Grid.ofRows
private theorem box27686_24_gram586_left_eq : splitChild? row27686Orientation.signs box27686_24_gram586_run0 0 0 3 7 (-10290783233313) false = box27686_24_gram586_left := by decide +kernel

private def box27686_24_gram586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram586_run0 0 0 3 7 (-10290783233313) true).map Grid.toRows)
private def box27686_24_gram586_right : Option (Grid 12) := box27686_24_gram586_rightRows.map Grid.ofRows
private theorem box27686_24_gram586_right_eq : splitChild? row27686Orientation.signs box27686_24_gram586_run0 0 0 3 7 (-10290783233313) true = box27686_24_gram586_right := by decide +kernel

private def box27686_24_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram586_left.bind (run row27686Orientation.signs 17 0x60525031a94098405273807384715371a0514031327087a375a38493a37143717031))).map Grid.toRows)
private def box27686_24_gram587_run0 : Option (Grid 12) := box27686_24_gram587_run0Rows.map Grid.ofRows
private theorem box27686_24_gram587_run0_eq : (box27686_24_gram586_left.bind (run row27686Orientation.signs 17 0x60525031a94098405273807384715371a0514031327087a375a38493a37143717031)) = box27686_24_gram587_run0 := by decide +kernel

private theorem box27686_24_gram587_run : box27686_24_gram586_left.bind (run row27686Orientation.signs 17 0x60525031a94098405273807384715371a0514031327087a375a38493a37143717031) = box27686_24_gram587_run0 :=
  box27686_24_gram587_run0_eq

private def box27686_24_gram587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram587_run0 0 0 1 7 (-89087985715642) false).map Grid.toRows)
private def box27686_24_gram587_left : Option (Grid 12) := box27686_24_gram587_leftRows.map Grid.ofRows
private theorem box27686_24_gram587_left_eq : splitChild? row27686Orientation.signs box27686_24_gram587_run0 0 0 1 7 (-89087985715642) false = box27686_24_gram587_left := by decide +kernel

private def box27686_24_gram587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram587_run0 0 0 1 7 (-89087985715642) true).map Grid.toRows)
private def box27686_24_gram587_right : Option (Grid 12) := box27686_24_gram587_rightRows.map Grid.ofRows
private theorem box27686_24_gram587_right_eq : splitChild? row27686Orientation.signs box27686_24_gram587_run0 0 0 1 7 (-89087985715642) true = box27686_24_gram587_right := by decide +kernel

private def box27686_24_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram587_left.bind (run row27686Orientation.signs 29 0x529696a5a67592a3a6939573a273527363523270a9409740961061a597a390a3a9835273a073a6539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_24_gram588_run0 : Option (Grid 12) := box27686_24_gram588_run0Rows.map Grid.ofRows
private theorem box27686_24_gram588_run0_eq : (box27686_24_gram587_left.bind (run row27686Orientation.signs 29 0x529696a5a67592a3a6939573a273527363523270a9409740961061a597a390a3a9835273a073a6539143635275a1a471a3716371537143717031)) = box27686_24_gram588_run0 := by decide +kernel

private theorem box27686_24_gram588_run : box27686_24_gram587_left.bind (run row27686Orientation.signs 29 0x529696a5a67592a3a6939573a273527363523270a9409740961061a597a390a3a9835273a073a6539143635275a1a471a3716371537143717031) = box27686_24_gram588_run0 :=
  box27686_24_gram588_run0_eq

def box27686_24_gram588 : Tree 12 := .close 29 0x529696a5a67592a3a6939573a273527363523270a9409740961061a597a390a3a9835273a073a6539143635275a1a471a3716371537143717031
private theorem box27686_24_gram588_checked : box27686_24_gram588.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram587_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram588_run (by decide +kernel)

private def box27686_24_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram587_right.bind (run row27686Orientation.signs 32 0x619060a996b898b696a586a561a5a675a6939873957385736352605276329571537187413270a9409740961061a597a387a375a390a38493a9835273a0735073a6539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_24_gram589_run0 : Option (Grid 12) := box27686_24_gram589_run0Rows.map Grid.ofRows
private theorem box27686_24_gram589_run0_eq : (box27686_24_gram587_right.bind (run row27686Orientation.signs 32 0x619060a996b898b696a586a561a5a675a6939873957385736352605276329571537187413270a9409740961061a597a387a375a390a38493a9835273a0735073a6539143635275a1a471a3716371537143717031)) = box27686_24_gram589_run0 := by decide +kernel

private def box27686_24_gram589_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram589_run0.bind (run row27686Orientation.signs 10 0x619060a996b898b696a586a561a5a675a6939873))).map Grid.toRows)
private def box27686_24_gram589_run32 : Option (Grid 12) := box27686_24_gram589_run32Rows.map Grid.ofRows
private theorem box27686_24_gram589_run32_eq : (box27686_24_gram589_run0.bind (run row27686Orientation.signs 10 0x619060a996b898b696a586a561a5a675a6939873)) = box27686_24_gram589_run32 := by decide +kernel

private theorem box27686_24_gram589_run : box27686_24_gram587_right.bind (run row27686Orientation.signs 42 0x619060a996b898b696a586a561a5a675a6939873957385736352605276329571537187413270a9409740961061a597a387a375a390a38493a9835273a0735073a6539143635275a1a471a3716371537143717031) = box27686_24_gram589_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x619060a996b898b696a586a561a5a675a6939873957385736352605276329571537187413270a9409740961061a597a387a375a390a38493a9835273a0735073a6539143635275a1a471a3716371537143717031 box27686_24_gram589_run0_eq (box27686_24_gram589_run32_eq)

def box27686_24_gram589 : Tree 12 := .close 42 0x619060a996b898b696a586a561a5a675a6939873957385736352605276329571537187413270a9409740961061a597a387a375a390a38493a9835273a0735073a6539143635275a1a471a3716371537143717031
private theorem box27686_24_gram589_checked : box27686_24_gram589.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram587_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram589_run (by decide +kernel)

def box27686_24_gram587 : Tree 12 := .split 17 0x60525031a94098405273807384715371a0514031327087a375a38493a37143717031 1 7 (-89087985715642) box27686_24_gram588 box27686_24_gram589
private theorem box27686_24_gram587_checked : box27686_24_gram587.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram586_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram587_run box27686_24_gram587_left_eq box27686_24_gram587_right_eq box27686_24_gram588_checked box27686_24_gram589_checked

private def box27686_24_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram586_right.bind (run row27686Orientation.signs 14 0xa940984084714031327075a384935273a0738073a371437170313270))).map Grid.toRows)
private def box27686_24_gram590_run0 : Option (Grid 12) := box27686_24_gram590_run0Rows.map Grid.ofRows
private theorem box27686_24_gram590_run0_eq : (box27686_24_gram586_right.bind (run row27686Orientation.signs 14 0xa940984084714031327075a384935273a0738073a371437170313270)) = box27686_24_gram590_run0 := by decide +kernel

private theorem box27686_24_gram590_run : box27686_24_gram586_right.bind (run row27686Orientation.signs 14 0xa940984084714031327075a384935273a0738073a371437170313270) = box27686_24_gram590_run0 :=
  box27686_24_gram590_run0_eq

private def box27686_24_gram590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram590_run0 0 0 1 7 (-89087985715642) false).map Grid.toRows)
private def box27686_24_gram590_left : Option (Grid 12) := box27686_24_gram590_leftRows.map Grid.ofRows
private theorem box27686_24_gram590_left_eq : splitChild? row27686Orientation.signs box27686_24_gram590_run0 0 0 1 7 (-89087985715642) false = box27686_24_gram590_left := by decide +kernel

private def box27686_24_gram590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram590_run0 0 0 1 7 (-89087985715642) true).map Grid.toRows)
private def box27686_24_gram590_right : Option (Grid 12) := box27686_24_gram590_rightRows.map Grid.ofRows
private theorem box27686_24_gram590_right_eq : splitChild? row27686Orientation.signs box27686_24_gram590_run0 0 0 1 7 (-89087985715642) true = box27686_24_gram590_right := by decide +kernel

private def box27686_24_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram590_left.bind (run row27686Orientation.signs 32 0x529696a592a3a693967395737692635296a195715371a62192a03270a940974061a597a375a390a3a983a27352732173a073a6539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_24_gram591_run0 : Option (Grid 12) := box27686_24_gram591_run0Rows.map Grid.ofRows
private theorem box27686_24_gram591_run0_eq : (box27686_24_gram590_left.bind (run row27686Orientation.signs 32 0x529696a592a3a693967395737692635296a195715371a62192a03270a940974061a597a375a390a3a983a27352732173a073a6539143635275a1a471a3716371537143717031)) = box27686_24_gram591_run0 := by decide +kernel

private def box27686_24_gram591_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram591_run0.bind (run row27686Orientation.signs 3 0x529696a592a3))).map Grid.toRows)
private def box27686_24_gram591_run32 : Option (Grid 12) := box27686_24_gram591_run32Rows.map Grid.ofRows
private theorem box27686_24_gram591_run32_eq : (box27686_24_gram591_run0.bind (run row27686Orientation.signs 3 0x529696a592a3)) = box27686_24_gram591_run32 := by decide +kernel

private theorem box27686_24_gram591_run : box27686_24_gram590_left.bind (run row27686Orientation.signs 35 0x529696a592a3a693967395737692635296a195715371a62192a03270a940974061a597a375a390a3a983a27352732173a073a6539143635275a1a471a3716371537143717031) = box27686_24_gram591_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x529696a592a3a693967395737692635296a195715371a62192a03270a940974061a597a375a390a3a983a27352732173a073a6539143635275a1a471a3716371537143717031 box27686_24_gram591_run0_eq (box27686_24_gram591_run32_eq)

def box27686_24_gram591 : Tree 12 := .close 35 0x529696a592a3a693967395737692635296a195715371a62192a03270a940974061a597a375a390a3a983a27352732173a073a6539143635275a1a471a3716371537143717031
private theorem box27686_24_gram591_checked : box27686_24_gram591.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram590_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram591_run (by decide +kernel)

private def box27686_24_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram590_right.bind (run row27686Orientation.signs 32 0x86b996b898b696a586a5a675a6939873957385739543635296715471537187413270a940974061a597a387a375a390a38493a9835273a073a65376539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_24_gram592_run0 : Option (Grid 12) := box27686_24_gram592_run0Rows.map Grid.ofRows
private theorem box27686_24_gram592_run0_eq : (box27686_24_gram590_right.bind (run row27686Orientation.signs 32 0x86b996b898b696a586a5a675a6939873957385739543635296715471537187413270a940974061a597a387a375a390a38493a9835273a073a65376539143635275a1a471a3716371537143717031)) = box27686_24_gram592_run0 := by decide +kernel

private def box27686_24_gram592_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram592_run0.bind (run row27686Orientation.signs 7 0x86b996b898b696a586a5a675a693))).map Grid.toRows)
private def box27686_24_gram592_run32 : Option (Grid 12) := box27686_24_gram592_run32Rows.map Grid.ofRows
private theorem box27686_24_gram592_run32_eq : (box27686_24_gram592_run0.bind (run row27686Orientation.signs 7 0x86b996b898b696a586a5a675a693)) = box27686_24_gram592_run32 := by decide +kernel

private theorem box27686_24_gram592_run : box27686_24_gram590_right.bind (run row27686Orientation.signs 39 0x86b996b898b696a586a5a675a6939873957385739543635296715471537187413270a940974061a597a387a375a390a38493a9835273a073a65376539143635275a1a471a3716371537143717031) = box27686_24_gram592_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x86b996b898b696a586a5a675a6939873957385739543635296715471537187413270a940974061a597a387a375a390a38493a9835273a073a65376539143635275a1a471a3716371537143717031 box27686_24_gram592_run0_eq (box27686_24_gram592_run32_eq)

def box27686_24_gram592 : Tree 12 := .close 39 0x86b996b898b696a586a5a675a6939873957385739543635296715471537187413270a940974061a597a387a375a390a38493a9835273a073a65376539143635275a1a471a3716371537143717031
private theorem box27686_24_gram592_checked : box27686_24_gram592.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram590_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram592_run (by decide +kernel)

def box27686_24_gram590 : Tree 12 := .split 14 0xa940984084714031327075a384935273a0738073a371437170313270 1 7 (-89087985715642) box27686_24_gram591 box27686_24_gram592
private theorem box27686_24_gram590_checked : box27686_24_gram590.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram586_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram590_run box27686_24_gram590_left_eq box27686_24_gram590_right_eq box27686_24_gram591_checked box27686_24_gram592_checked

def box27686_24_gram586 : Tree 12 := .split 13 0x6320985395436052857187a35273507387a175a154a1a471a371 3 7 (-10290783233313) box27686_24_gram587 box27686_24_gram590
private theorem box27686_24_gram586_checked : box27686_24_gram586.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram582_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram586_run box27686_24_gram586_left_eq box27686_24_gram586_right_eq box27686_24_gram587_checked box27686_24_gram590_checked

def box27686_24_gram582 : Tree 12 := .split 5 0x40313270537143717031 1 10 (128860601135484) box27686_24_gram583 box27686_24_gram586
private theorem box27686_24_gram582_checked : box27686_24_gram582.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram581_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram582_run box27686_24_gram582_left_eq box27686_24_gram582_right_eq box27686_24_gram583_checked box27686_24_gram586_checked

private def box27686_24_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram581_right.bind (run row27686Orientation.signs 8 0x64516320403132706072547143717031))).map Grid.toRows)
private def box27686_24_gram593_run0 : Option (Grid 12) := box27686_24_gram593_run0Rows.map Grid.ofRows
private theorem box27686_24_gram593_run0_eq : (box27686_24_gram581_right.bind (run row27686Orientation.signs 8 0x64516320403132706072547143717031)) = box27686_24_gram593_run0 := by decide +kernel

private theorem box27686_24_gram593_run : box27686_24_gram581_right.bind (run row27686Orientation.signs 8 0x64516320403132706072547143717031) = box27686_24_gram593_run0 :=
  box27686_24_gram593_run0_eq

private def box27686_24_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram593_run0 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram593_left : Option (Grid 12) := box27686_24_gram593_leftRows.map Grid.ofRows
private theorem box27686_24_gram593_left_eq : splitChild? row27686Orientation.signs box27686_24_gram593_run0 0 0 1 10 (128860601135484) false = box27686_24_gram593_left := by decide +kernel

private def box27686_24_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram593_run0 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram593_right : Option (Grid 12) := box27686_24_gram593_rightRows.map Grid.ofRows
private theorem box27686_24_gram593_right_eq : splitChild? row27686Orientation.signs box27686_24_gram593_run0 0 0 1 10 (128860601135484) true = box27686_24_gram593_right := by decide +kernel

private def box27686_24_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram593_left.bind (run row27686Orientation.signs 28 0x763298408493635298403210527321733210213032102173807398539543847153712130321084a787a375a3217387a175a1a471a3712130))).map Grid.toRows)
private def box27686_24_gram594_run0 : Option (Grid 12) := box27686_24_gram594_run0Rows.map Grid.ofRows
private theorem box27686_24_gram594_run0_eq : (box27686_24_gram593_left.bind (run row27686Orientation.signs 28 0x763298408493635298403210527321733210213032102173807398539543847153712130321084a787a375a3217387a175a1a471a3712130)) = box27686_24_gram594_run0 := by decide +kernel

private theorem box27686_24_gram594_run : box27686_24_gram593_left.bind (run row27686Orientation.signs 28 0x763298408493635298403210527321733210213032102173807398539543847153712130321084a787a375a3217387a175a1a471a3712130) = box27686_24_gram594_run0 :=
  box27686_24_gram594_run0_eq

private def box27686_24_gram594_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram594_run0 0 0 3 7 (-10290783233313) false).map Grid.toRows)
private def box27686_24_gram594_left : Option (Grid 12) := box27686_24_gram594_leftRows.map Grid.ofRows
private theorem box27686_24_gram594_left_eq : splitChild? row27686Orientation.signs box27686_24_gram594_run0 0 0 3 7 (-10290783233313) false = box27686_24_gram594_left := by decide +kernel

private def box27686_24_gram594_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram594_run0 0 0 3 7 (-10290783233313) true).map Grid.toRows)
private def box27686_24_gram594_right : Option (Grid 12) := box27686_24_gram594_rightRows.map Grid.ofRows
private theorem box27686_24_gram594_right_eq : splitChild? row27686Orientation.signs box27686_24_gram594_run0 0 0 3 7 (-10290783233313) true = box27686_24_gram594_right := by decide +kernel

private def box27686_24_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram594_left.bind (run row27686Orientation.signs 32 0xa9659574a6939683975395626352321086b996b8a67596a392a3a273763296a18621a94098402130321061a5a67590a38493a98382735273817321738073a653635284715471637153714031a9409840321087a375a352732173a07380739143a371537143717031))).map Grid.toRows)
private def box27686_24_gram595_run0 : Option (Grid 12) := box27686_24_gram595_run0Rows.map Grid.ofRows
private theorem box27686_24_gram595_run0_eq : (box27686_24_gram594_left.bind (run row27686Orientation.signs 32 0xa9659574a6939683975395626352321086b996b8a67596a392a3a273763296a18621a94098402130321061a5a67590a38493a98382735273817321738073a653635284715471637153714031a9409840321087a375a352732173a07380739143a371537143717031)) = box27686_24_gram595_run0 := by decide +kernel

private def box27686_24_gram595_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram595_run0.bind (run row27686Orientation.signs 20 0xa9659574a6939683975395626352321086b996b8a67596a392a3a273763296a18621a94098402130))).map Grid.toRows)
private def box27686_24_gram595_run32 : Option (Grid 12) := box27686_24_gram595_run32Rows.map Grid.ofRows
private theorem box27686_24_gram595_run32_eq : (box27686_24_gram595_run0.bind (run row27686Orientation.signs 20 0xa9659574a6939683975395626352321086b996b8a67596a392a3a273763296a18621a94098402130)) = box27686_24_gram595_run32 := by decide +kernel

private theorem box27686_24_gram595_run : box27686_24_gram594_left.bind (run row27686Orientation.signs 52 0xa9659574a6939683975395626352321086b996b8a67596a392a3a273763296a18621a94098402130321061a5a67590a38493a98382735273817321738073a653635284715471637153714031a9409840321087a375a352732173a07380739143a371537143717031) = box27686_24_gram595_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0xa9659574a6939683975395626352321086b996b8a67596a392a3a273763296a18621a94098402130321061a5a67590a38493a98382735273817321738073a653635284715471637153714031a9409840321087a375a352732173a07380739143a371537143717031 box27686_24_gram595_run0_eq (box27686_24_gram595_run32_eq)

def box27686_24_gram595 : Tree 12 := .close 52 0xa9659574a6939683975395626352321086b996b8a67596a392a3a273763296a18621a94098402130321061a5a67590a38493a98382735273817321738073a653635284715471637153714031a9409840321087a375a352732173a07380739143a371537143717031
private theorem box27686_24_gram595_checked : box27686_24_gram595.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram594_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram595_run (by decide +kernel)

private def box27686_24_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram594_right.bind (run row27686Orientation.signs 32 0x604164906190645060a996b898b6a67596a363526052763250318621a9409840321086b961a596a390a38493a9839873827352738173217380735073a653635296a184715471537197314031a9409840321061a5a67587a375a380a3a98352732173a073a6539143a371637143717031))).map Grid.toRows)
private def box27686_24_gram596_run0 : Option (Grid 12) := box27686_24_gram596_run0Rows.map Grid.ofRows
private theorem box27686_24_gram596_run0_eq : (box27686_24_gram594_right.bind (run row27686Orientation.signs 32 0x604164906190645060a996b898b6a67596a363526052763250318621a9409840321086b961a596a390a38493a9839873827352738173217380735073a653635296a184715471537197314031a9409840321061a5a67587a375a380a3a98352732173a073a6539143a371637143717031)) = box27686_24_gram596_run0 := by decide +kernel

private def box27686_24_gram596_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram596_run0.bind (run row27686Orientation.signs 24 0x604164906190645060a996b898b6a67596a363526052763250318621a9409840321086b961a596a390a38493a9839873))).map Grid.toRows)
private def box27686_24_gram596_run32 : Option (Grid 12) := box27686_24_gram596_run32Rows.map Grid.ofRows
private theorem box27686_24_gram596_run32_eq : (box27686_24_gram596_run0.bind (run row27686Orientation.signs 24 0x604164906190645060a996b898b6a67596a363526052763250318621a9409840321086b961a596a390a38493a9839873)) = box27686_24_gram596_run32 := by decide +kernel

private theorem box27686_24_gram596_run : box27686_24_gram594_right.bind (run row27686Orientation.signs 56 0x604164906190645060a996b898b6a67596a363526052763250318621a9409840321086b961a596a390a38493a9839873827352738173217380735073a653635296a184715471537197314031a9409840321061a5a67587a375a380a3a98352732173a073a6539143a371637143717031) = box27686_24_gram596_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x604164906190645060a996b898b6a67596a363526052763250318621a9409840321086b961a596a390a38493a9839873827352738173217380735073a653635296a184715471537197314031a9409840321061a5a67587a375a380a3a98352732173a073a6539143a371637143717031 box27686_24_gram596_run0_eq (box27686_24_gram596_run32_eq)

def box27686_24_gram596 : Tree 12 := .close 56 0x604164906190645060a996b898b6a67596a363526052763250318621a9409840321086b961a596a390a38493a9839873827352738173217380735073a653635296a184715471537197314031a9409840321061a5a67587a375a380a3a98352732173a073a6539143a371637143717031
private theorem box27686_24_gram596_checked : box27686_24_gram596.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram594_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram596_run (by decide +kernel)

def box27686_24_gram594 : Tree 12 := .split 28 0x763298408493635298403210527321733210213032102173807398539543847153712130321084a787a375a3217387a175a1a471a3712130 3 7 (-10290783233313) box27686_24_gram595 box27686_24_gram596
private theorem box27686_24_gram594_checked : box27686_24_gram594.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram593_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram594_run box27686_24_gram594_left_eq box27686_24_gram594_right_eq box27686_24_gram595_checked box27686_24_gram596_checked

private def box27686_24_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram593_right.bind (run row27686Orientation.signs 2 0x537175a1))).map Grid.toRows)
private def box27686_24_gram597_run0 : Option (Grid 12) := box27686_24_gram597_run0Rows.map Grid.ofRows
private theorem box27686_24_gram597_run0_eq : (box27686_24_gram593_right.bind (run row27686Orientation.signs 2 0x537175a1)) = box27686_24_gram597_run0 := by decide +kernel

private theorem box27686_24_gram597_run : box27686_24_gram593_right.bind (run row27686Orientation.signs 2 0x537175a1) = box27686_24_gram597_run0 :=
  box27686_24_gram597_run0_eq

private def box27686_24_gram597_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram597_run0 0 0 3 7 (-10290783233313) false).map Grid.toRows)
private def box27686_24_gram597_left : Option (Grid 12) := box27686_24_gram597_leftRows.map Grid.ofRows
private theorem box27686_24_gram597_left_eq : splitChild? row27686Orientation.signs box27686_24_gram597_run0 0 0 3 7 (-10290783233313) false = box27686_24_gram597_left := by decide +kernel

private def box27686_24_gram597_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram597_run0 0 0 3 7 (-10290783233313) true).map Grid.toRows)
private def box27686_24_gram597_right : Option (Grid 12) := box27686_24_gram597_rightRows.map Grid.ofRows
private theorem box27686_24_gram597_right_eq : splitChild? row27686Orientation.signs box27686_24_gram597_run0 0 0 3 7 (-10290783233313) true = box27686_24_gram597_right := by decide +kernel

private def box27686_24_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram597_left.bind (run row27686Orientation.signs 12 0x52732173914021303210503140312130321075a321734371))).map Grid.toRows)
private def box27686_24_gram598_run0 : Option (Grid 12) := box27686_24_gram598_run0Rows.map Grid.ofRows
private theorem box27686_24_gram598_run0_eq : (box27686_24_gram597_left.bind (run row27686Orientation.signs 12 0x52732173914021303210503140312130321075a321734371)) = box27686_24_gram598_run0 := by decide +kernel

private theorem box27686_24_gram598_run : box27686_24_gram597_left.bind (run row27686Orientation.signs 12 0x52732173914021303210503140312130321075a321734371) = box27686_24_gram598_run0 :=
  box27686_24_gram598_run0_eq

private def box27686_24_gram598_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram598_run0 0 0 1 7 (-77724381309972) false).map Grid.toRows)
private def box27686_24_gram598_left : Option (Grid 12) := box27686_24_gram598_leftRows.map Grid.ofRows
private theorem box27686_24_gram598_left_eq : splitChild? row27686Orientation.signs box27686_24_gram598_run0 0 0 1 7 (-77724381309972) false = box27686_24_gram598_left := by decide +kernel

private def box27686_24_gram598_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram598_run0 0 0 1 7 (-77724381309972) true).map Grid.toRows)
private def box27686_24_gram598_right : Option (Grid 12) := box27686_24_gram598_rightRows.map Grid.ofRows
private theorem box27686_24_gram598_right_eq : splitChild? row27686Orientation.signs box27686_24_gram598_run0 0 0 1 7 (-77724381309972) true = box27686_24_gram598_right := by decide +kernel

private def box27686_24_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram598_left.bind (run row27686Orientation.signs 32 0x529696a5a67592a3a693a273527395436352547163715371a9409610321061a5957475a352732173a073a653914390436352605275a1a4715471a37153714371973170313210))).map Grid.toRows)
private def box27686_24_gram599_run0 : Option (Grid 12) := box27686_24_gram599_run0Rows.map Grid.ofRows
private theorem box27686_24_gram599_run0_eq : (box27686_24_gram598_left.bind (run row27686Orientation.signs 32 0x529696a5a67592a3a693a273527395436352547163715371a9409610321061a5957475a352732173a073a653914390436352605275a1a4715471a37153714371973170313210)) = box27686_24_gram599_run0 := by decide +kernel

private def box27686_24_gram599_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram599_run0.bind (run row27686Orientation.signs 3 0x529696a5a675))).map Grid.toRows)
private def box27686_24_gram599_run32 : Option (Grid 12) := box27686_24_gram599_run32Rows.map Grid.ofRows
private theorem box27686_24_gram599_run32_eq : (box27686_24_gram599_run0.bind (run row27686Orientation.signs 3 0x529696a5a675)) = box27686_24_gram599_run32 := by decide +kernel

private theorem box27686_24_gram599_run : box27686_24_gram598_left.bind (run row27686Orientation.signs 35 0x529696a5a67592a3a693a273527395436352547163715371a9409610321061a5957475a352732173a073a653914390436352605275a1a4715471a37153714371973170313210) = box27686_24_gram599_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x529696a5a67592a3a693a273527395436352547163715371a9409610321061a5957475a352732173a073a653914390436352605275a1a4715471a37153714371973170313210 box27686_24_gram599_run0_eq (box27686_24_gram599_run32_eq)

def box27686_24_gram599 : Tree 12 := .close 35 0x529696a5a67592a3a693a273527395436352547163715371a9409610321061a5957475a352732173a073a653914390436352605275a1a4715471a37153714371973170313210
private theorem box27686_24_gram599_checked : box27686_24_gram599.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram598_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram599_run (by decide +kernel)

private def box27686_24_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram598_right.bind (run row27686Orientation.signs 31 0x529696a592a3a693a2739543635254716371a9409610321061a5a675957452732173a073a653914390436352605275a1a4715471a3715371437170313210))).map Grid.toRows)
private def box27686_24_gram600_run0 : Option (Grid 12) := box27686_24_gram600_run0Rows.map Grid.ofRows
private theorem box27686_24_gram600_run0_eq : (box27686_24_gram598_right.bind (run row27686Orientation.signs 31 0x529696a592a3a693a2739543635254716371a9409610321061a5a675957452732173a073a653914390436352605275a1a4715471a3715371437170313210)) = box27686_24_gram600_run0 := by decide +kernel

private theorem box27686_24_gram600_run : box27686_24_gram598_right.bind (run row27686Orientation.signs 31 0x529696a592a3a693a2739543635254716371a9409610321061a5a675957452732173a073a653914390436352605275a1a4715471a3715371437170313210) = box27686_24_gram600_run0 :=
  box27686_24_gram600_run0_eq

def box27686_24_gram600 : Tree 12 := .close 31 0x529696a592a3a693a2739543635254716371a9409610321061a5a675957452732173a073a653914390436352605275a1a4715471a3715371437170313210
private theorem box27686_24_gram600_checked : box27686_24_gram600.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram598_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram600_run (by decide +kernel)

def box27686_24_gram598 : Tree 12 := .split 12 0x52732173914021303210503140312130321075a321734371 1 7 (-77724381309972) box27686_24_gram599 box27686_24_gram600
private theorem box27686_24_gram598_checked : box27686_24_gram598.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram597_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram598_run box27686_24_gram598_left_eq box27686_24_gram598_right_eq box27686_24_gram599_checked box27686_24_gram600_checked

private def box27686_24_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram597_right.bind (run row27686Orientation.signs 24 0x61a5a2732173765332102173a62191403210217387a1321061a5a2732173a653635240313210527321739143a3714371))).map Grid.toRows)
private def box27686_24_gram601_run0 : Option (Grid 12) := box27686_24_gram601_run0Rows.map Grid.ofRows
private theorem box27686_24_gram601_run0_eq : (box27686_24_gram597_right.bind (run row27686Orientation.signs 24 0x61a5a2732173765332102173a62191403210217387a1321061a5a2732173a653635240313210527321739143a3714371)) = box27686_24_gram601_run0 := by decide +kernel

private theorem box27686_24_gram601_run : box27686_24_gram597_right.bind (run row27686Orientation.signs 24 0x61a5a2732173765332102173a62191403210217387a1321061a5a2732173a653635240313210527321739143a3714371) = box27686_24_gram601_run0 :=
  box27686_24_gram601_run0_eq

private def box27686_24_gram601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram601_run0 0 0 1 7 (-77724381309972) false).map Grid.toRows)
private def box27686_24_gram601_left : Option (Grid 12) := box27686_24_gram601_leftRows.map Grid.ofRows
private theorem box27686_24_gram601_left_eq : splitChild? row27686Orientation.signs box27686_24_gram601_run0 0 0 1 7 (-77724381309972) false = box27686_24_gram601_left := by decide +kernel

private def box27686_24_gram601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram601_run0 0 0 1 7 (-77724381309972) true).map Grid.toRows)
private def box27686_24_gram601_right : Option (Grid 12) := box27686_24_gram601_rightRows.map Grid.ofRows
private theorem box27686_24_gram601_right_eq : splitChild? row27686Orientation.signs box27686_24_gram601_run0 0 0 1 7 (-77724381309972) true = box27686_24_gram601_right := by decide +kernel

private def box27686_24_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram601_left.bind (run row27686Orientation.signs 32 0x529696a592a3a693a98352739543956263529671547153719731762192a0a9409840321061a575a380a38493a27352732173a073807391439043763275a1a4718471a371537143717031a6213210))).map Grid.toRows)
private def box27686_24_gram602_run0 : Option (Grid 12) := box27686_24_gram602_run0Rows.map Grid.ofRows
private theorem box27686_24_gram602_run0_eq : (box27686_24_gram601_left.bind (run row27686Orientation.signs 32 0x529696a592a3a693a98352739543956263529671547153719731762192a0a9409840321061a575a380a38493a27352732173a073807391439043763275a1a4718471a371537143717031a6213210)) = box27686_24_gram602_run0 := by decide +kernel

private def box27686_24_gram602_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram602_run0.bind (run row27686Orientation.signs 7 0x529696a592a3a693a98352739543))).map Grid.toRows)
private def box27686_24_gram602_run32 : Option (Grid 12) := box27686_24_gram602_run32Rows.map Grid.ofRows
private theorem box27686_24_gram602_run32_eq : (box27686_24_gram602_run0.bind (run row27686Orientation.signs 7 0x529696a592a3a693a98352739543)) = box27686_24_gram602_run32 := by decide +kernel

private theorem box27686_24_gram602_run : box27686_24_gram601_left.bind (run row27686Orientation.signs 39 0x529696a592a3a693a98352739543956263529671547153719731762192a0a9409840321061a575a380a38493a27352732173a073807391439043763275a1a4718471a371537143717031a6213210) = box27686_24_gram602_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x529696a592a3a693a98352739543956263529671547153719731762192a0a9409840321061a575a380a38493a27352732173a073807391439043763275a1a4718471a371537143717031a6213210 box27686_24_gram602_run0_eq (box27686_24_gram602_run32_eq)

def box27686_24_gram602 : Tree 12 := .close 39 0x529696a592a3a693a98352739543956263529671547153719731762192a0a9409840321061a575a380a38493a27352732173a073807391439043763275a1a4718471a371537143717031a6213210
private theorem box27686_24_gram602_checked : box27686_24_gram602.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram601_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram602_run (by decide +kernel)

private def box27686_24_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram601_right.bind (run row27686Orientation.signs 32 0x529696a592a3a693a27352739543635296715471637153719731a9403210a675957475a352732173a07391439043763275a1a4715471a37153714371973170313210))).map Grid.toRows)
private def box27686_24_gram603_run0 : Option (Grid 12) := box27686_24_gram603_run0Rows.map Grid.ofRows
private theorem box27686_24_gram603_run0_eq : (box27686_24_gram601_right.bind (run row27686Orientation.signs 32 0x529696a592a3a693a27352739543635296715471637153719731a9403210a675957475a352732173a07391439043763275a1a4715471a37153714371973170313210)) = box27686_24_gram603_run0 := by decide +kernel

private def box27686_24_gram603_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram603_run0.bind (run row27686Orientation.signs 1 0x5296))).map Grid.toRows)
private def box27686_24_gram603_run32 : Option (Grid 12) := box27686_24_gram603_run32Rows.map Grid.ofRows
private theorem box27686_24_gram603_run32_eq : (box27686_24_gram603_run0.bind (run row27686Orientation.signs 1 0x5296)) = box27686_24_gram603_run32 := by decide +kernel

private theorem box27686_24_gram603_run : box27686_24_gram601_right.bind (run row27686Orientation.signs 33 0x529696a592a3a693a27352739543635296715471637153719731a9403210a675957475a352732173a07391439043763275a1a4715471a37153714371973170313210) = box27686_24_gram603_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x529696a592a3a693a27352739543635296715471637153719731a9403210a675957475a352732173a07391439043763275a1a4715471a37153714371973170313210 box27686_24_gram603_run0_eq (box27686_24_gram603_run32_eq)

def box27686_24_gram603 : Tree 12 := .close 33 0x529696a592a3a693a27352739543635296715471637153719731a9403210a675957475a352732173a07391439043763275a1a4715471a37153714371973170313210
private theorem box27686_24_gram603_checked : box27686_24_gram603.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram601_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram603_run (by decide +kernel)

def box27686_24_gram601 : Tree 12 := .split 24 0x61a5a2732173765332102173a62191403210217387a1321061a5a2732173a653635240313210527321739143a3714371 1 7 (-77724381309972) box27686_24_gram602 box27686_24_gram603
private theorem box27686_24_gram601_checked : box27686_24_gram601.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram597_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram601_run box27686_24_gram601_left_eq box27686_24_gram601_right_eq box27686_24_gram602_checked box27686_24_gram603_checked

def box27686_24_gram597 : Tree 12 := .split 2 0x537175a1 3 7 (-10290783233313) box27686_24_gram598 box27686_24_gram601
private theorem box27686_24_gram597_checked : box27686_24_gram597.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram593_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram597_run box27686_24_gram597_left_eq box27686_24_gram597_right_eq box27686_24_gram598_checked box27686_24_gram601_checked

def box27686_24_gram593 : Tree 12 := .split 8 0x64516320403132706072547143717031 1 10 (128860601135484) box27686_24_gram594 box27686_24_gram597
private theorem box27686_24_gram593_checked : box27686_24_gram593.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram581_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram593_run box27686_24_gram593_left_eq box27686_24_gram593_right_eq box27686_24_gram594_checked box27686_24_gram597_checked

def box27686_24_gram581 : Tree 12 := .split 0 0x0 1 7 (-83406183512807) box27686_24_gram582 box27686_24_gram593
theorem box27686_24_gram581_checked : box27686_24_gram581.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram561_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram581_run box27686_24_gram581_left_eq box27686_24_gram581_right_eq box27686_24_gram582_checked box27686_24_gram593_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
