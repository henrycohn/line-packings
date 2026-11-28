module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram612_left.bind (run row27686Orientation.signs 3 0x403150737031))).map Grid.toRows)
private def box27686_23_gram613_run0 : Option (Grid 12) := box27686_23_gram613_run0Rows.map Grid.ofRows
private theorem box27686_23_gram613_run0_eq : (box27686_23_gram612_left.bind (run row27686Orientation.signs 3 0x403150737031)) = box27686_23_gram613_run0 := by decide +kernel

private theorem box27686_23_gram613_run : box27686_23_gram612_left.bind (run row27686Orientation.signs 3 0x403150737031) = box27686_23_gram613_run0 :=
  box27686_23_gram613_run0_eq

private def box27686_23_gram613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram613_run0 0 0 1 10 (151290085734442) false).map Grid.toRows)
private def box27686_23_gram613_left : Option (Grid 12) := box27686_23_gram613_leftRows.map Grid.ofRows
private theorem box27686_23_gram613_left_eq : splitChild? row27686Orientation.signs box27686_23_gram613_run0 0 0 1 10 (151290085734442) false = box27686_23_gram613_left := by decide +kernel

private def box27686_23_gram613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram613_run0 0 0 1 10 (151290085734442) true).map Grid.toRows)
private def box27686_23_gram613_right : Option (Grid 12) := box27686_23_gram613_rightRows.map Grid.ofRows
private theorem box27686_23_gram613_right_eq : splitChild? row27686Orientation.signs box27686_23_gram613_run0 0 0 1 10 (151290085734442) true = box27686_23_gram613_right := by decide +kernel

private def box27686_23_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram613_left.bind (run row27686Orientation.signs 4 0x87a3a34187a1a471))).map Grid.toRows)
private def box27686_23_gram614_run0 : Option (Grid 12) := box27686_23_gram614_run0Rows.map Grid.ofRows
private theorem box27686_23_gram614_run0_eq : (box27686_23_gram613_left.bind (run row27686Orientation.signs 4 0x87a3a34187a1a471)) = box27686_23_gram614_run0 := by decide +kernel

private theorem box27686_23_gram614_run : box27686_23_gram613_left.bind (run row27686Orientation.signs 4 0x87a3a34187a1a471) = box27686_23_gram614_run0 :=
  box27686_23_gram614_run0_eq

private def box27686_23_gram614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram614_run0 0 0 1 7 (-105745263104633) false).map Grid.toRows)
private def box27686_23_gram614_left : Option (Grid 12) := box27686_23_gram614_leftRows.map Grid.ofRows
private theorem box27686_23_gram614_left_eq : splitChild? row27686Orientation.signs box27686_23_gram614_run0 0 0 1 7 (-105745263104633) false = box27686_23_gram614_left := by decide +kernel

private def box27686_23_gram614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram614_run0 0 0 1 7 (-105745263104633) true).map Grid.toRows)
private def box27686_23_gram614_right : Option (Grid 12) := box27686_23_gram614_rightRows.map Grid.ofRows
private theorem box27686_23_gram614_right_eq : splitChild? row27686Orientation.signs box27686_23_gram614_run0 0 0 1 7 (-105745263104633) true = box27686_23_gram614_right := by decide +kernel

private def box27686_23_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram614_left.bind (run row27686Orientation.signs 13 0x9840849384714031981084a78073914375a1a471437197417031))).map Grid.toRows)
private def box27686_23_gram615_run0 : Option (Grid 12) := box27686_23_gram615_run0Rows.map Grid.ofRows
private theorem box27686_23_gram615_run0_eq : (box27686_23_gram614_left.bind (run row27686Orientation.signs 13 0x9840849384714031981084a78073914375a1a471437197417031)) = box27686_23_gram615_run0 := by decide +kernel

private theorem box27686_23_gram615_run : box27686_23_gram614_left.bind (run row27686Orientation.signs 13 0x9840849384714031981084a78073914375a1a471437197417031) = box27686_23_gram615_run0 :=
  box27686_23_gram615_run0_eq

private def box27686_23_gram615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram615_run0 0 0 3 7 (1088028038546) false).map Grid.toRows)
private def box27686_23_gram615_left : Option (Grid 12) := box27686_23_gram615_leftRows.map Grid.ofRows
private theorem box27686_23_gram615_left_eq : splitChild? row27686Orientation.signs box27686_23_gram615_run0 0 0 3 7 (1088028038546) false = box27686_23_gram615_left := by decide +kernel

private def box27686_23_gram615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram615_run0 0 0 3 7 (1088028038546) true).map Grid.toRows)
private def box27686_23_gram615_right : Option (Grid 12) := box27686_23_gram615_rightRows.map Grid.ofRows
private theorem box27686_23_gram615_right_eq : splitChild? row27686Orientation.signs box27686_23_gram615_run0 0 0 3 7 (1088028038546) true = box27686_23_gram615_right := by decide +kernel

private def box27686_23_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram615_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b3a9a9b8b7a8ba81b781a940b398b1988793b1939873817390739740b39887a38793987352739173a0739073a34140313270974087a3a37143717031))).map Grid.toRows)
private def box27686_23_gram616_run0 : Option (Grid 12) := box27686_23_gram616_run0Rows.map Grid.ofRows
private theorem box27686_23_gram616_run0_eq : (box27686_23_gram615_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b3a9a9b8b7a8ba81b781a940b398b1988793b1939873817390739740b39887a38793987352739173a0739073a34140313270974087a3a37143717031)) = box27686_23_gram616_run0 := by decide +kernel

private def box27686_23_gram616_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram616_run0.bind (run row27686Orientation.signs 2 0x52b6b265))).map Grid.toRows)
private def box27686_23_gram616_run32 : Option (Grid 12) := box27686_23_gram616_run32Rows.map Grid.ofRows
private theorem box27686_23_gram616_run32_eq : (box27686_23_gram616_run0.bind (run row27686Orientation.signs 2 0x52b6b265)) = box27686_23_gram616_run32 := by decide +kernel

private theorem box27686_23_gram616_run : box27686_23_gram615_left.bind (run row27686Orientation.signs 34 0x52b6b265b573b273b3a9a9b8b7a8ba81b781a940b398b1988793b1939873817390739740b39887a38793987352739173a0739073a34140313270974087a3a37143717031) = box27686_23_gram616_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x52b6b265b573b273b3a9a9b8b7a8ba81b781a940b398b1988793b1939873817390739740b39887a38793987352739173a0739073a34140313270974087a3a37143717031 box27686_23_gram616_run0_eq (box27686_23_gram616_run32_eq)

def box27686_23_gram616 : Tree 12 := .close 34 0x52b6b265b573b273b3a9a9b8b7a8ba81b781a940b398b1988793b1939873817390739740b39887a38793987352739173a0739073a34140313270974087a3a37143717031
private theorem box27686_23_gram616_checked : box27686_23_gram616.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram615_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram616_run (by decide +kernel)

private def box27686_23_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram615_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a8b398ba81b198b193987391738173a9409740b39887a38793987352739073a051a341503140313270974087a3a371537143717031))).map Grid.toRows)
private def box27686_23_gram617_run0 : Option (Grid 12) := box27686_23_gram617_run0Rows.map Grid.ofRows
private theorem box27686_23_gram617_run0_eq : (box27686_23_gram615_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a8b398ba81b198b193987391738173a9409740b39887a38793987352739073a051a341503140313270974087a3a371537143717031)) = box27686_23_gram617_run0 := by decide +kernel

private def box27686_23_gram617_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram617_run0.bind (run row27686Orientation.signs 2 0x52b6b265))).map Grid.toRows)
private def box27686_23_gram617_run32 : Option (Grid 12) := box27686_23_gram617_run32Rows.map Grid.ofRows
private theorem box27686_23_gram617_run32_eq : (box27686_23_gram617_run0.bind (run row27686Orientation.signs 2 0x52b6b265)) = box27686_23_gram617_run32 := by decide +kernel

private theorem box27686_23_gram617_run : box27686_23_gram615_right.bind (run row27686Orientation.signs 34 0x52b6b265b573b273b781b3a9a9b8b7a8b398ba81b198b193987391738173a9409740b39887a38793987352739073a051a341503140313270974087a3a371537143717031) = box27686_23_gram617_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x52b6b265b573b273b781b3a9a9b8b7a8b398ba81b198b193987391738173a9409740b39887a38793987352739073a051a341503140313270974087a3a371537143717031 box27686_23_gram617_run0_eq (box27686_23_gram617_run32_eq)

def box27686_23_gram617 : Tree 12 := .close 34 0x52b6b265b573b273b781b3a9a9b8b7a8b398ba81b198b193987391738173a9409740b39887a38793987352739073a051a341503140313270974087a3a371537143717031
private theorem box27686_23_gram617_checked : box27686_23_gram617.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram615_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram617_run (by decide +kernel)

def box27686_23_gram615 : Tree 12 := .split 13 0x9840849384714031981084a78073914375a1a471437197417031 3 7 (1088028038546) box27686_23_gram616 box27686_23_gram617
private theorem box27686_23_gram615_checked : box27686_23_gram615.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram614_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram615_run box27686_23_gram615_left_eq box27686_23_gram615_right_eq box27686_23_gram616_checked box27686_23_gram617_checked

private def box27686_23_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram614_right.bind (run row27686Orientation.signs 14 0x98408493847197314031981084738073914387a175a1a47143717031))).map Grid.toRows)
private def box27686_23_gram618_run0 : Option (Grid 12) := box27686_23_gram618_run0Rows.map Grid.ofRows
private theorem box27686_23_gram618_run0_eq : (box27686_23_gram614_right.bind (run row27686Orientation.signs 14 0x98408493847197314031981084738073914387a175a1a47143717031)) = box27686_23_gram618_run0 := by decide +kernel

private theorem box27686_23_gram618_run : box27686_23_gram614_right.bind (run row27686Orientation.signs 14 0x98408493847197314031981084738073914387a175a1a47143717031) = box27686_23_gram618_run0 :=
  box27686_23_gram618_run0_eq

private def box27686_23_gram618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram618_run0 0 0 3 7 (1088028038546) false).map Grid.toRows)
private def box27686_23_gram618_left : Option (Grid 12) := box27686_23_gram618_leftRows.map Grid.ofRows
private theorem box27686_23_gram618_left_eq : splitChild? row27686Orientation.signs box27686_23_gram618_run0 0 0 3 7 (1088028038546) false = box27686_23_gram618_left := by decide +kernel

private def box27686_23_gram618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram618_run0 0 0 3 7 (1088028038546) true).map Grid.toRows)
private def box27686_23_gram618_right : Option (Grid 12) := box27686_23_gram618_rightRows.map Grid.ofRows
private theorem box27686_23_gram618_right_eq : splitChild? row27686Orientation.signs box27686_23_gram618_run0 0 0 3 7 (1088028038546) true = box27686_23_gram618_right := by decide +kernel

private def box27686_23_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram618_left.bind (run row27686Orientation.signs 32 0x76a3a69376939673975376926372956276919681a9409740914086b996b861a592a3917390739681a6218621632186b996b861a598739671a6218621974086b996b861a59173907376a29671a621862192a0a9409740914061a582739173817390737653a62161a587939873a051a62161a55073a65363529740632087a375a3a273927352732173a0739073637260525371a341503140313270974075a35273765363725371437170313270))).map Grid.toRows)
private def box27686_23_gram619_run0 : Option (Grid 12) := box27686_23_gram619_run0Rows.map Grid.ofRows
private theorem box27686_23_gram619_run0_eq : (box27686_23_gram618_left.bind (run row27686Orientation.signs 32 0x76a3a69376939673975376926372956276919681a9409740914086b996b861a592a3917390739681a6218621632186b996b861a598739671a6218621974086b996b861a59173907376a29671a621862192a0a9409740914061a582739173817390737653a62161a587939873a051a62161a55073a65363529740632087a375a3a273927352732173a0739073637260525371a341503140313270974075a35273765363725371437170313270)) = box27686_23_gram619_run0 := by decide +kernel

private def box27686_23_gram619_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram619_run0.bind (run row27686Orientation.signs 32 0x76a3a69376939673975376926372956276919681a9409740914086b996b861a592a3917390739681a6218621632186b996b861a598739671a6218621974086b996b861a59173907376a29671a621862192a0a9409740914061a582739173817390737653a62161a587939873))).map Grid.toRows)
private def box27686_23_gram619_run32 : Option (Grid 12) := box27686_23_gram619_run32Rows.map Grid.ofRows
private theorem box27686_23_gram619_run32_eq : (box27686_23_gram619_run0.bind (run row27686Orientation.signs 32 0x76a3a69376939673975376926372956276919681a9409740914086b996b861a592a3917390739681a6218621632186b996b861a598739671a6218621974086b996b861a59173907376a29671a621862192a0a9409740914061a582739173817390737653a62161a587939873)) = box27686_23_gram619_run32 := by decide +kernel

private def box27686_23_gram619_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram619_run32.bind (run row27686Orientation.signs 22 0x76a3a69376939673975376926372956276919681a9409740914086b996b861a592a3917390739681a6218621))).map Grid.toRows)
private def box27686_23_gram619_run64 : Option (Grid 12) := box27686_23_gram619_run64Rows.map Grid.ofRows
private theorem box27686_23_gram619_run64_eq : (box27686_23_gram619_run32.bind (run row27686Orientation.signs 22 0x76a3a69376939673975376926372956276919681a9409740914086b996b861a592a3917390739681a6218621)) = box27686_23_gram619_run64 := by decide +kernel

private theorem box27686_23_gram619_run : box27686_23_gram618_left.bind (run row27686Orientation.signs 86 0x76a3a69376939673975376926372956276919681a9409740914086b996b861a592a3917390739681a6218621632186b996b861a598739671a6218621974086b996b861a59173907376a29671a621862192a0a9409740914061a582739173817390737653a62161a587939873a051a62161a55073a65363529740632087a375a3a273927352732173a0739073637260525371a341503140313270974075a35273765363725371437170313270) = box27686_23_gram619_run64 :=
  run_from_eq row27686Orientation.signs 32 54 0x76a3a69376939673975376926372956276919681a9409740914086b996b861a592a3917390739681a6218621632186b996b861a598739671a6218621974086b996b861a59173907376a29671a621862192a0a9409740914061a582739173817390737653a62161a587939873a051a62161a55073a65363529740632087a375a3a273927352732173a0739073637260525371a341503140313270974075a35273765363725371437170313270 box27686_23_gram619_run0_eq (run_from_eq row27686Orientation.signs 32 22 0x76a3a69376939673975376926372956276919681a9409740914086b996b861a592a3917390739681a6218621632186b996b861a598739671a6218621974086b996b861a59173907376a29671a621862192a0a9409740914061a582739173817390737653a62161a587939873 box27686_23_gram619_run32_eq (box27686_23_gram619_run64_eq))

def box27686_23_gram619 : Tree 12 := .close 86 0x76a3a69376939673975376926372956276919681a9409740914086b996b861a592a3917390739681a6218621632186b996b861a598739671a6218621974086b996b861a59173907376a29671a621862192a0a9409740914061a582739173817390737653a62161a587939873a051a62161a55073a65363529740632087a375a3a273927352732173a0739073637260525371a341503140313270974075a35273765363725371437170313270
private theorem box27686_23_gram619_checked : box27686_23_gram619.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram618_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram619_run (by decide +kernel)

private def box27686_23_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram618_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696737691968186216321974086b996b861a5987391738173907376a29671a62186219740914086b996b861a587939873907376a29671a6218621974061a5827391738173907376a2a62161a587939873a6219740914061a59073a6216152974087a3a273527321736372a34140313270a3716371537143717031))).map Grid.toRows)
private def box27686_23_gram620_run0 : Option (Grid 12) := box27686_23_gram620_run0Rows.map Grid.ofRows
private theorem box27686_23_gram620_run0_eq : (box27686_23_gram618_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696737691968186216321974086b996b861a5987391738173907376a29671a62186219740914086b996b861a587939873907376a29671a6218621974061a5827391738173907376a2a62161a587939873a6219740914061a59073a6216152974087a3a273527321736372a34140313270a3716371537143717031)) = box27686_23_gram620_run0 := by decide +kernel

private def box27686_23_gram620_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram620_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696737691968186216321974086b996b861a5987391738173907376a29671a62186219740914086b996b861a587939873907376a29671a6218621))).map Grid.toRows)
private def box27686_23_gram620_run32 : Option (Grid 12) := box27686_23_gram620_run32Rows.map Grid.ofRows
private theorem box27686_23_gram620_run32_eq : (box27686_23_gram620_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696737691968186216321974086b996b861a5987391738173907376a29671a62186219740914086b996b861a587939873907376a29671a6218621)) = box27686_23_gram620_run32 := by decide +kernel

private def box27686_23_gram620_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram620_run32.bind (run row27686Orientation.signs 1 0x63b9))).map Grid.toRows)
private def box27686_23_gram620_run64 : Option (Grid 12) := box27686_23_gram620_run64Rows.map Grid.ofRows
private theorem box27686_23_gram620_run64_eq : (box27686_23_gram620_run32.bind (run row27686Orientation.signs 1 0x63b9)) = box27686_23_gram620_run64 := by decide +kernel

private theorem box27686_23_gram620_run : box27686_23_gram618_right.bind (run row27686Orientation.signs 65 0x63b996b8b39898b696737691968186216321974086b996b861a5987391738173907376a29671a62186219740914086b996b861a587939873907376a29671a6218621974061a5827391738173907376a2a62161a587939873a6219740914061a59073a6216152974087a3a273527321736372a34140313270a3716371537143717031) = box27686_23_gram620_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x63b996b8b39898b696737691968186216321974086b996b861a5987391738173907376a29671a62186219740914086b996b861a587939873907376a29671a6218621974061a5827391738173907376a2a62161a587939873a6219740914061a59073a6216152974087a3a273527321736372a34140313270a3716371537143717031 box27686_23_gram620_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x63b996b8b39898b696737691968186216321974086b996b861a5987391738173907376a29671a62186219740914086b996b861a587939873907376a29671a6218621 box27686_23_gram620_run32_eq (box27686_23_gram620_run64_eq))

def box27686_23_gram620 : Tree 12 := .close 65 0x63b996b8b39898b696737691968186216321974086b996b861a5987391738173907376a29671a62186219740914086b996b861a587939873907376a29671a6218621974061a5827391738173907376a2a62161a587939873a6219740914061a59073a6216152974087a3a273527321736372a34140313270a3716371537143717031
private theorem box27686_23_gram620_checked : box27686_23_gram620.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram618_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram620_run (by decide +kernel)

def box27686_23_gram618 : Tree 12 := .split 14 0x98408493847197314031981084738073914387a175a1a47143717031 3 7 (1088028038546) box27686_23_gram619 box27686_23_gram620
private theorem box27686_23_gram618_checked : box27686_23_gram618.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram614_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram618_run box27686_23_gram618_left_eq box27686_23_gram618_right_eq box27686_23_gram619_checked box27686_23_gram620_checked

def box27686_23_gram614 : Tree 12 := .split 4 0x87a3a34187a1a471 1 7 (-105745263104633) box27686_23_gram615 box27686_23_gram618
private theorem box27686_23_gram614_checked : box27686_23_gram614.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram613_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram614_run box27686_23_gram614_left_eq box27686_23_gram614_right_eq box27686_23_gram615_checked box27686_23_gram618_checked

private def box27686_23_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram613_right.bind (run row27686Orientation.signs 11 0x98a397a387a3a341a94084a787a387a1a471a051a341))).map Grid.toRows)
private def box27686_23_gram621_run0 : Option (Grid 12) := box27686_23_gram621_run0Rows.map Grid.ofRows
private theorem box27686_23_gram621_run0_eq : (box27686_23_gram613_right.bind (run row27686Orientation.signs 11 0x98a397a387a3a341a94084a787a387a1a471a051a341)) = box27686_23_gram621_run0 := by decide +kernel

private theorem box27686_23_gram621_run : box27686_23_gram613_right.bind (run row27686Orientation.signs 11 0x98a397a387a3a341a94084a787a387a1a471a051a341) = box27686_23_gram621_run0 :=
  box27686_23_gram621_run0_eq

private def box27686_23_gram621_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram621_run0 0 0 1 7 (-105745263104633) false).map Grid.toRows)
private def box27686_23_gram621_left : Option (Grid 12) := box27686_23_gram621_leftRows.map Grid.ofRows
private theorem box27686_23_gram621_left_eq : splitChild? row27686Orientation.signs box27686_23_gram621_run0 0 0 1 7 (-105745263104633) false = box27686_23_gram621_left := by decide +kernel

private def box27686_23_gram621_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram621_run0 0 0 1 7 (-105745263104633) true).map Grid.toRows)
private def box27686_23_gram621_right : Option (Grid 12) := box27686_23_gram621_rightRows.map Grid.ofRows
private theorem box27686_23_gram621_right_eq : splitChild? row27686Orientation.signs box27686_23_gram621_run0 0 0 1 7 (-105745263104633) true = box27686_23_gram621_right := by decide +kernel

private def box27686_23_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram621_left.bind (run row27686Orientation.signs 9 0xa341403198408493807375a1a47184714371))).map Grid.toRows)
private def box27686_23_gram622_run0 : Option (Grid 12) := box27686_23_gram622_run0Rows.map Grid.ofRows
private theorem box27686_23_gram622_run0_eq : (box27686_23_gram621_left.bind (run row27686Orientation.signs 9 0xa341403198408493807375a1a47184714371)) = box27686_23_gram622_run0 := by decide +kernel

private theorem box27686_23_gram622_run : box27686_23_gram621_left.bind (run row27686Orientation.signs 9 0xa341403198408493807375a1a47184714371) = box27686_23_gram622_run0 :=
  box27686_23_gram622_run0_eq

private def box27686_23_gram622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram622_run0 0 0 3 7 (1088028038546) false).map Grid.toRows)
private def box27686_23_gram622_left : Option (Grid 12) := box27686_23_gram622_leftRows.map Grid.ofRows
private theorem box27686_23_gram622_left_eq : splitChild? row27686Orientation.signs box27686_23_gram622_run0 0 0 3 7 (1088028038546) false = box27686_23_gram622_left := by decide +kernel

private def box27686_23_gram622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram622_run0 0 0 3 7 (1088028038546) true).map Grid.toRows)
private def box27686_23_gram622_right : Option (Grid 12) := box27686_23_gram622_rightRows.map Grid.ofRows
private theorem box27686_23_gram622_right_eq : splitChild? row27686Orientation.signs box27686_23_gram622_run0 0 0 3 7 (1088028038546) true = box27686_23_gram622_right := by decide +kernel

private def box27686_23_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram622_left.bind (run row27686Orientation.signs 32 0xb253b562b3a9a9b8b2a852b6b375b265b2a3b57382735273ba81b7815371a940b7a8b398b1988793b193ba839873917381739740b39887a375a387939873a273a07390735371a34140313270974087a343717031))).map Grid.toRows)
private def box27686_23_gram623_run0 : Option (Grid 12) := box27686_23_gram623_run0Rows.map Grid.ofRows
private theorem box27686_23_gram623_run0_eq : (box27686_23_gram622_left.bind (run row27686Orientation.signs 32 0xb253b562b3a9a9b8b2a852b6b375b265b2a3b57382735273ba81b7815371a940b7a8b398b1988793b193ba839873917381739740b39887a375a387939873a273a07390735371a34140313270974087a343717031)) = box27686_23_gram623_run0 := by decide +kernel

private def box27686_23_gram623_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram623_run0.bind (run row27686Orientation.signs 10 0xb253b562b3a9a9b8b2a852b6b375b265b2a3b573))).map Grid.toRows)
private def box27686_23_gram623_run32 : Option (Grid 12) := box27686_23_gram623_run32Rows.map Grid.ofRows
private theorem box27686_23_gram623_run32_eq : (box27686_23_gram623_run0.bind (run row27686Orientation.signs 10 0xb253b562b3a9a9b8b2a852b6b375b265b2a3b573)) = box27686_23_gram623_run32 := by decide +kernel

private theorem box27686_23_gram623_run : box27686_23_gram622_left.bind (run row27686Orientation.signs 42 0xb253b562b3a9a9b8b2a852b6b375b265b2a3b57382735273ba81b7815371a940b7a8b398b1988793b193ba839873917381739740b39887a375a387939873a273a07390735371a34140313270974087a343717031) = box27686_23_gram623_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xb253b562b3a9a9b8b2a852b6b375b265b2a3b57382735273ba81b7815371a940b7a8b398b1988793b193ba839873917381739740b39887a375a387939873a273a07390735371a34140313270974087a343717031 box27686_23_gram623_run0_eq (box27686_23_gram623_run32_eq)

def box27686_23_gram623 : Tree 12 := .close 42 0xb253b562b3a9a9b8b2a852b6b375b265b2a3b57382735273ba81b7815371a940b7a8b398b1988793b193ba839873917381739740b39887a375a387939873a273a07390735371a34140313270974087a343717031
private theorem box27686_23_gram623_checked : box27686_23_gram623.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram622_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram623_run (by decide +kernel)

private def box27686_23_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram622_right.bind (run row27686Orientation.signs 32 0xb253b562b3a9a9b8b2a852b6b375b265b2a3b5738273ba81b781a940b7a8b398b1988793b193ba83987352739173817390739740b39887a375a387939873a2739073a051a341503140313270974087a3537143717031))).map Grid.toRows)
private def box27686_23_gram624_run0 : Option (Grid 12) := box27686_23_gram624_run0Rows.map Grid.ofRows
private theorem box27686_23_gram624_run0_eq : (box27686_23_gram622_right.bind (run row27686Orientation.signs 32 0xb253b562b3a9a9b8b2a852b6b375b265b2a3b5738273ba81b781a940b7a8b398b1988793b193ba83987352739173817390739740b39887a375a387939873a2739073a051a341503140313270974087a3537143717031)) = box27686_23_gram624_run0 := by decide +kernel

private def box27686_23_gram624_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram624_run0.bind (run row27686Orientation.signs 11 0xb253b562b3a9a9b8b2a852b6b375b265b2a3b5738273))).map Grid.toRows)
private def box27686_23_gram624_run32 : Option (Grid 12) := box27686_23_gram624_run32Rows.map Grid.ofRows
private theorem box27686_23_gram624_run32_eq : (box27686_23_gram624_run0.bind (run row27686Orientation.signs 11 0xb253b562b3a9a9b8b2a852b6b375b265b2a3b5738273)) = box27686_23_gram624_run32 := by decide +kernel

private theorem box27686_23_gram624_run : box27686_23_gram622_right.bind (run row27686Orientation.signs 43 0xb253b562b3a9a9b8b2a852b6b375b265b2a3b5738273ba81b781a940b7a8b398b1988793b193ba83987352739173817390739740b39887a375a387939873a2739073a051a341503140313270974087a3537143717031) = box27686_23_gram624_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xb253b562b3a9a9b8b2a852b6b375b265b2a3b5738273ba81b781a940b7a8b398b1988793b193ba83987352739173817390739740b39887a375a387939873a2739073a051a341503140313270974087a3537143717031 box27686_23_gram624_run0_eq (box27686_23_gram624_run32_eq)

def box27686_23_gram624 : Tree 12 := .close 43 0xb253b562b3a9a9b8b2a852b6b375b265b2a3b5738273ba81b781a940b7a8b398b1988793b193ba83987352739173817390739740b39887a375a387939873a2739073a051a341503140313270974087a3537143717031
private theorem box27686_23_gram624_checked : box27686_23_gram624.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram622_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram624_run (by decide +kernel)

def box27686_23_gram622 : Tree 12 := .split 9 0xa341403198408493807375a1a47184714371 3 7 (1088028038546) box27686_23_gram623 box27686_23_gram624
private theorem box27686_23_gram622_checked : box27686_23_gram622.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram621_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram622_run box27686_23_gram622_left_eq box27686_23_gram622_right_eq box27686_23_gram623_checked box27686_23_gram624_checked

private def box27686_23_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram621_right.bind (run row27686Orientation.signs 20 0x605250315273537175a3928382a15371a34140313270a94098408493807375a1a471847143717031))).map Grid.toRows)
private def box27686_23_gram625_run0 : Option (Grid 12) := box27686_23_gram625_run0Rows.map Grid.ofRows
private theorem box27686_23_gram625_run0_eq : (box27686_23_gram621_right.bind (run row27686Orientation.signs 20 0x605250315273537175a3928382a15371a34140313270a94098408493807375a1a471847143717031)) = box27686_23_gram625_run0 := by decide +kernel

private theorem box27686_23_gram625_run : box27686_23_gram621_right.bind (run row27686Orientation.signs 20 0x605250315273537175a3928382a15371a34140313270a94098408493807375a1a471847143717031) = box27686_23_gram625_run0 :=
  box27686_23_gram625_run0_eq

private def box27686_23_gram625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram625_run0 0 0 3 7 (1088028038546) false).map Grid.toRows)
private def box27686_23_gram625_left : Option (Grid 12) := box27686_23_gram625_leftRows.map Grid.ofRows
private theorem box27686_23_gram625_left_eq : splitChild? row27686Orientation.signs box27686_23_gram625_run0 0 0 3 7 (1088028038546) false = box27686_23_gram625_left := by decide +kernel

private def box27686_23_gram625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram625_run0 0 0 3 7 (1088028038546) true).map Grid.toRows)
private def box27686_23_gram625_right : Option (Grid 12) := box27686_23_gram625_rightRows.map Grid.ofRows
private theorem box27686_23_gram625_right_eq : splitChild? row27686Orientation.signs box27686_23_gram625_run0 0 0 3 7 (1088028038546) true = box27686_23_gram625_right := by decide +kernel

private def box27686_23_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram625_left.bind (run row27686Orientation.signs 32 0x7693967397537692637297629562769196719740914063b996b861a5b375b792769296715371a621862186b996b8b39861a5b26592a390a39873b573a273827352739173817321739671a621862192a032a0a94097409140b39861a5a675b79487a375a390a38793b78397839873a2738273917381732173a6537653635287a15371a051a34140313270a9409740632087a375a390a35273a07350735371437170313270))).map Grid.toRows)
private def box27686_23_gram626_run0 : Option (Grid 12) := box27686_23_gram626_run0Rows.map Grid.ofRows
private theorem box27686_23_gram626_run0_eq : (box27686_23_gram625_left.bind (run row27686Orientation.signs 32 0x7693967397537692637297629562769196719740914063b996b861a5b375b792769296715371a621862186b996b8b39861a5b26592a390a39873b573a273827352739173817321739671a621862192a032a0a94097409140b39861a5a675b79487a375a390a38793b78397839873a2738273917381732173a6537653635287a15371a051a34140313270a9409740632087a375a390a35273a07350735371437170313270)) = box27686_23_gram626_run0 := by decide +kernel

private def box27686_23_gram626_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram626_run0.bind (run row27686Orientation.signs 32 0x7693967397537692637297629562769196719740914063b996b861a5b375b792769296715371a621862186b996b8b39861a5b26592a390a39873b573a273827352739173817321739671a621862192a032a0a94097409140b39861a5a675b79487a375a3))).map Grid.toRows)
private def box27686_23_gram626_run32 : Option (Grid 12) := box27686_23_gram626_run32Rows.map Grid.ofRows
private theorem box27686_23_gram626_run32_eq : (box27686_23_gram626_run0.bind (run row27686Orientation.signs 32 0x7693967397537692637297629562769196719740914063b996b861a5b375b792769296715371a621862186b996b8b39861a5b26592a390a39873b573a273827352739173817321739671a621862192a032a0a94097409140b39861a5a675b79487a375a3)) = box27686_23_gram626_run32 := by decide +kernel

private def box27686_23_gram626_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram626_run32.bind (run row27686Orientation.signs 18 0x7693967397537692637297629562769196719740914063b996b861a5b375b79276929671))).map Grid.toRows)
private def box27686_23_gram626_run64 : Option (Grid 12) := box27686_23_gram626_run64Rows.map Grid.ofRows
private theorem box27686_23_gram626_run64_eq : (box27686_23_gram626_run32.bind (run row27686Orientation.signs 18 0x7693967397537692637297629562769196719740914063b996b861a5b375b79276929671)) = box27686_23_gram626_run64 := by decide +kernel

private theorem box27686_23_gram626_run : box27686_23_gram625_left.bind (run row27686Orientation.signs 82 0x7693967397537692637297629562769196719740914063b996b861a5b375b792769296715371a621862186b996b8b39861a5b26592a390a39873b573a273827352739173817321739671a621862192a032a0a94097409140b39861a5a675b79487a375a390a38793b78397839873a2738273917381732173a6537653635287a15371a051a34140313270a9409740632087a375a390a35273a07350735371437170313270) = box27686_23_gram626_run64 :=
  run_from_eq row27686Orientation.signs 32 50 0x7693967397537692637297629562769196719740914063b996b861a5b375b792769296715371a621862186b996b8b39861a5b26592a390a39873b573a273827352739173817321739671a621862192a032a0a94097409140b39861a5a675b79487a375a390a38793b78397839873a2738273917381732173a6537653635287a15371a051a34140313270a9409740632087a375a390a35273a07350735371437170313270 box27686_23_gram626_run0_eq (run_from_eq row27686Orientation.signs 32 18 0x7693967397537692637297629562769196719740914063b996b861a5b375b792769296715371a621862186b996b8b39861a5b26592a390a39873b573a273827352739173817321739671a621862192a032a0a94097409140b39861a5a675b79487a375a3 box27686_23_gram626_run32_eq (box27686_23_gram626_run64_eq))

def box27686_23_gram626 : Tree 12 := .close 82 0x7693967397537692637297629562769196719740914063b996b861a5b375b792769296715371a621862186b996b8b39861a5b26592a390a39873b573a273827352739173817321739671a621862192a032a0a94097409140b39861a5a675b79487a375a390a38793b78397839873a2738273917381732173a6537653635287a15371a051a34140313270a9409740632087a375a390a35273a07350735371437170313270
private theorem box27686_23_gram626_checked : box27686_23_gram626.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram625_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram626_run (by decide +kernel)

private def box27686_23_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram625_right.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a5967376929671a6218621632192a086b996b861a581739671a62186219740914061a5a67592a390a38793987391738173a65376536352a9409740632090a3a2738273527321735371a051a341503140313270a94087a375a3a073537143717031))).map Grid.toRows)
private def box27686_23_gram627_run0 : Option (Grid 12) := box27686_23_gram627_run0Rows.map Grid.ofRows
private theorem box27686_23_gram627_run0_eq : (box27686_23_gram625_right.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a5967376929671a6218621632192a086b996b861a581739671a62186219740914061a5a67592a390a38793987391738173a65376536352a9409740632090a3a2738273527321735371a051a341503140313270a94087a375a3a073537143717031)) = box27686_23_gram627_run0 := by decide +kernel

private def box27686_23_gram627_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram627_run0.bind (run row27686Orientation.signs 22 0x8691862186b996b898b661a5967376929671a6218621632192a086b996b861a581739671a621862197409140))).map Grid.toRows)
private def box27686_23_gram627_run32 : Option (Grid 12) := box27686_23_gram627_run32Rows.map Grid.ofRows
private theorem box27686_23_gram627_run32_eq : (box27686_23_gram627_run0.bind (run row27686Orientation.signs 22 0x8691862186b996b898b661a5967376929671a6218621632192a086b996b861a581739671a621862197409140)) = box27686_23_gram627_run32 := by decide +kernel

private theorem box27686_23_gram627_run : box27686_23_gram625_right.bind (run row27686Orientation.signs 54 0x8691862186b996b898b661a5967376929671a6218621632192a086b996b861a581739671a62186219740914061a5a67592a390a38793987391738173a65376536352a9409740632090a3a2738273527321735371a051a341503140313270a94087a375a3a073537143717031) = box27686_23_gram627_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x8691862186b996b898b661a5967376929671a6218621632192a086b996b861a581739671a62186219740914061a5a67592a390a38793987391738173a65376536352a9409740632090a3a2738273527321735371a051a341503140313270a94087a375a3a073537143717031 box27686_23_gram627_run0_eq (box27686_23_gram627_run32_eq)

def box27686_23_gram627 : Tree 12 := .close 54 0x8691862186b996b898b661a5967376929671a6218621632192a086b996b861a581739671a62186219740914061a5a67592a390a38793987391738173a65376536352a9409740632090a3a2738273527321735371a051a341503140313270a94087a375a3a073537143717031
private theorem box27686_23_gram627_checked : box27686_23_gram627.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram625_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram627_run (by decide +kernel)

def box27686_23_gram625 : Tree 12 := .split 20 0x605250315273537175a3928382a15371a34140313270a94098408493807375a1a471847143717031 3 7 (1088028038546) box27686_23_gram626 box27686_23_gram627
private theorem box27686_23_gram625_checked : box27686_23_gram625.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram621_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram625_run box27686_23_gram625_left_eq box27686_23_gram625_right_eq box27686_23_gram626_checked box27686_23_gram627_checked

def box27686_23_gram621 : Tree 12 := .split 11 0x98a397a387a3a341a94084a787a387a1a471a051a341 1 7 (-105745263104633) box27686_23_gram622 box27686_23_gram625
private theorem box27686_23_gram621_checked : box27686_23_gram621.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram613_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram621_run box27686_23_gram621_left_eq box27686_23_gram621_right_eq box27686_23_gram622_checked box27686_23_gram625_checked

def box27686_23_gram613 : Tree 12 := .split 3 0x403150737031 1 10 (151290085734442) box27686_23_gram614 box27686_23_gram621
theorem box27686_23_gram613_checked : box27686_23_gram613.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram612_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram613_run box27686_23_gram613_left_eq box27686_23_gram613_right_eq box27686_23_gram614_checked box27686_23_gram621_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
