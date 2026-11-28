module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_28_gram901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram885_right.bind (run row27686Orientation.signs 3 0x87a3a3414371))).map Grid.toRows)
private def box27686_28_gram901_run0 : Option (Grid 12) := box27686_28_gram901_run0Rows.map Grid.ofRows
private theorem box27686_28_gram901_run0_eq : (box27686_28_gram885_right.bind (run row27686Orientation.signs 3 0x87a3a3414371)) = box27686_28_gram901_run0 := by decide +kernel

private theorem box27686_28_gram901_run : box27686_28_gram885_right.bind (run row27686Orientation.signs 3 0x87a3a3414371) = box27686_28_gram901_run0 :=
  box27686_28_gram901_run0_eq

private def box27686_28_gram901_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram901_run0 0 0 1 7 (-85142843986939) false).map Grid.toRows)
private def box27686_28_gram901_left : Option (Grid 12) := box27686_28_gram901_leftRows.map Grid.ofRows
private theorem box27686_28_gram901_left_eq : splitChild? row27686Orientation.signs box27686_28_gram901_run0 0 0 1 7 (-85142843986939) false = box27686_28_gram901_left := by decide +kernel

private def box27686_28_gram901_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram901_run0 0 0 1 7 (-85142843986939) true).map Grid.toRows)
private def box27686_28_gram901_right : Option (Grid 12) := box27686_28_gram901_rightRows.map Grid.ofRows
private theorem box27686_28_gram901_right_eq : splitChild? row27686Orientation.signs box27686_28_gram901_run0 0 0 1 7 (-85142843986939) true = box27686_28_gram901_right := by decide +kernel

private def box27686_28_gram902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram901_left.bind (run row27686Orientation.signs 13 0x98408493847197314031981084a780739143a471637143717031))).map Grid.toRows)
private def box27686_28_gram902_run0 : Option (Grid 12) := box27686_28_gram902_run0Rows.map Grid.ofRows
private theorem box27686_28_gram902_run0_eq : (box27686_28_gram901_left.bind (run row27686Orientation.signs 13 0x98408493847197314031981084a780739143a471637143717031)) = box27686_28_gram902_run0 := by decide +kernel

private theorem box27686_28_gram902_run : box27686_28_gram901_left.bind (run row27686Orientation.signs 13 0x98408493847197314031981084a780739143a471637143717031) = box27686_28_gram902_run0 :=
  box27686_28_gram902_run0_eq

private def box27686_28_gram902_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram902_run0 0 0 1 10 (151987267514819) false).map Grid.toRows)
private def box27686_28_gram902_left : Option (Grid 12) := box27686_28_gram902_leftRows.map Grid.ofRows
private theorem box27686_28_gram902_left_eq : splitChild? row27686Orientation.signs box27686_28_gram902_run0 0 0 1 10 (151987267514819) false = box27686_28_gram902_left := by decide +kernel

private def box27686_28_gram902_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram902_run0 0 0 1 10 (151987267514819) true).map Grid.toRows)
private def box27686_28_gram902_right : Option (Grid 12) := box27686_28_gram902_rightRows.map Grid.ofRows
private theorem box27686_28_gram902_right_eq : splitChild? row27686Orientation.signs box27686_28_gram902_run0 0 0 1 10 (151987267514819) true = box27686_28_gram902_right := by decide +kernel

private def box27686_28_gram903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram902_left.bind (run row27686Orientation.signs 3 0x75a1a471a341))).map Grid.toRows)
private def box27686_28_gram903_run0 : Option (Grid 12) := box27686_28_gram903_run0Rows.map Grid.ofRows
private theorem box27686_28_gram903_run0_eq : (box27686_28_gram902_left.bind (run row27686Orientation.signs 3 0x75a1a471a341)) = box27686_28_gram903_run0 := by decide +kernel

private theorem box27686_28_gram903_run : box27686_28_gram902_left.bind (run row27686Orientation.signs 3 0x75a1a471a341) = box27686_28_gram903_run0 :=
  box27686_28_gram903_run0_eq

private def box27686_28_gram903_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram903_run0 0 0 3 7 (15074752960754) false).map Grid.toRows)
private def box27686_28_gram903_left : Option (Grid 12) := box27686_28_gram903_leftRows.map Grid.ofRows
private theorem box27686_28_gram903_left_eq : splitChild? row27686Orientation.signs box27686_28_gram903_run0 0 0 3 7 (15074752960754) false = box27686_28_gram903_left := by decide +kernel

private def box27686_28_gram903_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram903_run0 0 0 3 7 (15074752960754) true).map Grid.toRows)
private def box27686_28_gram903_right : Option (Grid 12) := box27686_28_gram903_rightRows.map Grid.ofRows
private theorem box27686_28_gram903_right_eq : splitChild? row27686Orientation.signs box27686_28_gram903_run0 0 0 3 7 (15074752960754) true = box27686_28_gram903_right := by decide +kernel

private def box27686_28_gram904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram903_left.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a59671a621862186b996b861a59673769286b996b89671a6218621632192a086b996b861a592a376a29671a6218621a940974086b961a590a3987376a29671a621914061a576a2a621a940974061a5a62161a590a382738173a6536352a94087a390a3a2735273217363725371a34140313270a94075a3a0739143537143717031))).map Grid.toRows)
private def box27686_28_gram904_run0 : Option (Grid 12) := box27686_28_gram904_run0Rows.map Grid.ofRows
private theorem box27686_28_gram904_run0_eq : (box27686_28_gram903_left.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a59671a621862186b996b861a59673769286b996b89671a6218621632192a086b996b861a592a376a29671a6218621a940974086b961a590a3987376a29671a621914061a576a2a621a940974061a5a62161a590a382738173a6536352a94087a390a3a2735273217363725371a34140313270a94075a3a0739143537143717031)) = box27686_28_gram904_run0 := by decide +kernel

private def box27686_28_gram904_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram904_run0.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a59671a621862186b996b861a59673769286b996b89671a6218621632192a086b996b861a592a376a29671a6218621a940974086b961a590a3987376a29671a621))).map Grid.toRows)
private def box27686_28_gram904_run32 : Option (Grid 12) := box27686_28_gram904_run32Rows.map Grid.ofRows
private theorem box27686_28_gram904_run32_eq : (box27686_28_gram904_run0.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a59671a621862186b996b861a59673769286b996b89671a6218621632192a086b996b861a592a376a29671a6218621a940974086b961a590a3987376a29671a621)) = box27686_28_gram904_run32 := by decide +kernel

private def box27686_28_gram904_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram904_run32.bind (run row27686Orientation.signs 6 0x8691862186b996b898b661a5))).map Grid.toRows)
private def box27686_28_gram904_run64 : Option (Grid 12) := box27686_28_gram904_run64Rows.map Grid.ofRows
private theorem box27686_28_gram904_run64_eq : (box27686_28_gram904_run32.bind (run row27686Orientation.signs 6 0x8691862186b996b898b661a5)) = box27686_28_gram904_run64 := by decide +kernel

private theorem box27686_28_gram904_run : box27686_28_gram903_left.bind (run row27686Orientation.signs 70 0x8691862186b996b898b661a59671a621862186b996b861a59673769286b996b89671a6218621632192a086b996b861a592a376a29671a6218621a940974086b961a590a3987376a29671a621914061a576a2a621a940974061a5a62161a590a382738173a6536352a94087a390a3a2735273217363725371a34140313270a94075a3a0739143537143717031) = box27686_28_gram904_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x8691862186b996b898b661a59671a621862186b996b861a59673769286b996b89671a6218621632192a086b996b861a592a376a29671a6218621a940974086b961a590a3987376a29671a621914061a576a2a621a940974061a5a62161a590a382738173a6536352a94087a390a3a2735273217363725371a34140313270a94075a3a0739143537143717031 box27686_28_gram904_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x8691862186b996b898b661a59671a621862186b996b861a59673769286b996b89671a6218621632192a086b996b861a592a376a29671a6218621a940974086b961a590a3987376a29671a621 box27686_28_gram904_run32_eq (box27686_28_gram904_run64_eq))

def box27686_28_gram904 : Tree 12 := .close 70 0x8691862186b996b898b661a59671a621862186b996b861a59673769286b996b89671a6218621632192a086b996b861a592a376a29671a6218621a940974086b961a590a3987376a29671a621914061a576a2a621a940974061a5a62161a590a382738173a6536352a94087a390a3a2735273217363725371a34140313270a94075a3a0739143537143717031
private theorem box27686_28_gram904_checked : box27686_28_gram904.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram903_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram904_run (by decide +kernel)

private def box27686_28_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram903_right.bind (run row27686Orientation.signs 15 0xa94090a35273537175a36372537140313270a94075a3a073537143717031))).map Grid.toRows)
private def box27686_28_gram905_run0 : Option (Grid 12) := box27686_28_gram905_run0Rows.map Grid.ofRows
private theorem box27686_28_gram905_run0_eq : (box27686_28_gram903_right.bind (run row27686Orientation.signs 15 0xa94090a35273537175a36372537140313270a94075a3a073537143717031)) = box27686_28_gram905_run0 := by decide +kernel

private theorem box27686_28_gram905_run : box27686_28_gram903_right.bind (run row27686Orientation.signs 15 0xa94090a35273537175a36372537140313270a94075a3a073537143717031) = box27686_28_gram905_run0 :=
  box27686_28_gram905_run0_eq

private def box27686_28_gram905_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram905_run0 0 0 1 7 (-90779292159762) false).map Grid.toRows)
private def box27686_28_gram905_left : Option (Grid 12) := box27686_28_gram905_leftRows.map Grid.ofRows
private theorem box27686_28_gram905_left_eq : splitChild? row27686Orientation.signs box27686_28_gram905_run0 0 0 1 7 (-90779292159762) false = box27686_28_gram905_left := by decide +kernel

private def box27686_28_gram905_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram905_run0 0 0 1 7 (-90779292159762) true).map Grid.toRows)
private def box27686_28_gram905_right : Option (Grid 12) := box27686_28_gram905_rightRows.map Grid.ofRows
private theorem box27686_28_gram905_right_eq : splitChild? row27686Orientation.signs box27686_28_gram905_run0 0 0 1 7 (-90779292159762) true = box27686_28_gram905_right := by decide +kernel

private def box27686_28_gram906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram905_left.bind (run row27686Orientation.signs 32 0x98b698739671862176219740914086b961a587a396a390a38193987382732173635296715371a3414031a62132a03270a9409740914061a5a67587a390a3a983a27352732173a073a65376539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_28_gram906_run0 : Option (Grid 12) := box27686_28_gram906_run0Rows.map Grid.ofRows
private theorem box27686_28_gram906_run0_eq : (box27686_28_gram905_left.bind (run row27686Orientation.signs 32 0x98b698739671862176219740914086b961a587a396a390a38193987382732173635296715371a3414031a62132a03270a9409740914061a5a67587a390a3a983a27352732173a073a65376539143635275a1a471a3716371537143717031)) = box27686_28_gram906_run0 := by decide +kernel

private def box27686_28_gram906_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram906_run0.bind (run row27686Orientation.signs 15 0x98b698739671862176219740914086b961a587a396a390a3819398738273))).map Grid.toRows)
private def box27686_28_gram906_run32 : Option (Grid 12) := box27686_28_gram906_run32Rows.map Grid.ofRows
private theorem box27686_28_gram906_run32_eq : (box27686_28_gram906_run0.bind (run row27686Orientation.signs 15 0x98b698739671862176219740914086b961a587a396a390a3819398738273)) = box27686_28_gram906_run32 := by decide +kernel

private theorem box27686_28_gram906_run : box27686_28_gram905_left.bind (run row27686Orientation.signs 47 0x98b698739671862176219740914086b961a587a396a390a38193987382732173635296715371a3414031a62132a03270a9409740914061a5a67587a390a3a983a27352732173a073a65376539143635275a1a471a3716371537143717031) = box27686_28_gram906_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x98b698739671862176219740914086b961a587a396a390a38193987382732173635296715371a3414031a62132a03270a9409740914061a5a67587a390a3a983a27352732173a073a65376539143635275a1a471a3716371537143717031 box27686_28_gram906_run0_eq (box27686_28_gram906_run32_eq)

def box27686_28_gram906 : Tree 12 := .close 47 0x98b698739671862176219740914086b961a587a396a390a38193987382732173635296715371a3414031a62132a03270a9409740914061a5a67587a390a3a983a27352732173a073a65376539143635275a1a471a3716371537143717031
private theorem box27686_28_gram906_checked : box27686_28_gram906.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram905_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram906_run (by decide +kernel)

private def box27686_28_gram907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram905_right.bind (run row27686Orientation.signs 32 0x96b898b69671862176219740914086b961a596a390a38193987382732173635282a19671a6213270a9409740914061a5a67587a390a3a27352732173a073a65376539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_28_gram907_run0 : Option (Grid 12) := box27686_28_gram907_run0Rows.map Grid.ofRows
private theorem box27686_28_gram907_run0_eq : (box27686_28_gram905_right.bind (run row27686Orientation.signs 32 0x96b898b69671862176219740914086b961a596a390a38193987382732173635282a19671a6213270a9409740914061a5a67587a390a3a27352732173a073a65376539143635275a1a471a3716371537143717031)) = box27686_28_gram907_run0 := by decide +kernel

private def box27686_28_gram907_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram907_run0.bind (run row27686Orientation.signs 10 0x96b898b69671862176219740914086b961a596a3))).map Grid.toRows)
private def box27686_28_gram907_run32 : Option (Grid 12) := box27686_28_gram907_run32Rows.map Grid.ofRows
private theorem box27686_28_gram907_run32_eq : (box27686_28_gram907_run0.bind (run row27686Orientation.signs 10 0x96b898b69671862176219740914086b961a596a3)) = box27686_28_gram907_run32 := by decide +kernel

private theorem box27686_28_gram907_run : box27686_28_gram905_right.bind (run row27686Orientation.signs 42 0x96b898b69671862176219740914086b961a596a390a38193987382732173635282a19671a6213270a9409740914061a5a67587a390a3a27352732173a073a65376539143635275a1a471a3716371537143717031) = box27686_28_gram907_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x96b898b69671862176219740914086b961a596a390a38193987382732173635282a19671a6213270a9409740914061a5a67587a390a3a27352732173a073a65376539143635275a1a471a3716371537143717031 box27686_28_gram907_run0_eq (box27686_28_gram907_run32_eq)

def box27686_28_gram907 : Tree 12 := .close 42 0x96b898b69671862176219740914086b961a596a390a38193987382732173635282a19671a6213270a9409740914061a5a67587a390a3a27352732173a073a65376539143635275a1a471a3716371537143717031
private theorem box27686_28_gram907_checked : box27686_28_gram907.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram905_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram907_run (by decide +kernel)

def box27686_28_gram905 : Tree 12 := .split 15 0xa94090a35273537175a36372537140313270a94075a3a073537143717031 1 7 (-90779292159762) box27686_28_gram906 box27686_28_gram907
private theorem box27686_28_gram905_checked : box27686_28_gram905.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram903_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram905_run box27686_28_gram905_left_eq box27686_28_gram905_right_eq box27686_28_gram906_checked box27686_28_gram907_checked

def box27686_28_gram903 : Tree 12 := .split 3 0x75a1a471a341 3 7 (15074752960754) box27686_28_gram904 box27686_28_gram905
private theorem box27686_28_gram903_checked : box27686_28_gram903.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram902_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram903_run box27686_28_gram903_left_eq box27686_28_gram903_right_eq box27686_28_gram904_checked box27686_28_gram905_checked

private def box27686_28_gram908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram902_right.bind (run row27686Orientation.signs 32 0x7692605232a092a3a273527332a0a27392a032a0a940974090a3a273503132a0a94075a390a3a273537132a0a94075a390a3a273a031403132a0a94043a75371a341a273a07375a1a471a341))).map Grid.toRows)
private def box27686_28_gram908_run0 : Option (Grid 12) := box27686_28_gram908_run0Rows.map Grid.ofRows
private theorem box27686_28_gram908_run0_eq : (box27686_28_gram902_right.bind (run row27686Orientation.signs 32 0x7692605232a092a3a273527332a0a27392a032a0a940974090a3a273503132a0a94075a390a3a273537132a0a94075a390a3a273a031403132a0a94043a75371a341a273a07375a1a471a341)) = box27686_28_gram908_run0 := by decide +kernel

private def box27686_28_gram908_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram908_run0.bind (run row27686Orientation.signs 6 0x7692605232a092a3a2735273))).map Grid.toRows)
private def box27686_28_gram908_run32 : Option (Grid 12) := box27686_28_gram908_run32Rows.map Grid.ofRows
private theorem box27686_28_gram908_run32_eq : (box27686_28_gram908_run0.bind (run row27686Orientation.signs 6 0x7692605232a092a3a2735273)) = box27686_28_gram908_run32 := by decide +kernel

private theorem box27686_28_gram908_run : box27686_28_gram902_right.bind (run row27686Orientation.signs 38 0x7692605232a092a3a273527332a0a27392a032a0a940974090a3a273503132a0a94075a390a3a273537132a0a94075a390a3a273a031403132a0a94043a75371a341a273a07375a1a471a341) = box27686_28_gram908_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x7692605232a092a3a273527332a0a27392a032a0a940974090a3a273503132a0a94075a390a3a273537132a0a94075a390a3a273a031403132a0a94043a75371a341a273a07375a1a471a341 box27686_28_gram908_run0_eq (box27686_28_gram908_run32_eq)

private def box27686_28_gram908_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram908_run32 0 0 3 7 (15074752960754) false).map Grid.toRows)
private def box27686_28_gram908_left : Option (Grid 12) := box27686_28_gram908_leftRows.map Grid.ofRows
private theorem box27686_28_gram908_left_eq : splitChild? row27686Orientation.signs box27686_28_gram908_run32 0 0 3 7 (15074752960754) false = box27686_28_gram908_left := by decide +kernel

private def box27686_28_gram908_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram908_run32 0 0 3 7 (15074752960754) true).map Grid.toRows)
private def box27686_28_gram908_right : Option (Grid 12) := box27686_28_gram908_rightRows.map Grid.ofRows
private theorem box27686_28_gram908_right_eq : splitChild? row27686Orientation.signs box27686_28_gram908_run32 0 0 3 7 (15074752960754) true = box27686_28_gram908_right := by decide +kernel

private def box27686_28_gram909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram908_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6987396718621762163219740914086b961a590a398739673827321737692635296714031a62132a0a9409740914043a761a5a67587a392a381a390a3a27352732173a65391436352403192a032a05273a0735371437170316320))).map Grid.toRows)
private def box27686_28_gram909_run0 : Option (Grid 12) := box27686_28_gram909_run0Rows.map Grid.ofRows
private theorem box27686_28_gram909_run0_eq : (box27686_28_gram908_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6987396718621762163219740914086b961a590a398739673827321737692635296714031a62132a0a9409740914043a761a5a67587a392a381a390a3a27352732173a65391436352403192a032a05273a0735371437170316320)) = box27686_28_gram909_run0 := by decide +kernel

private def box27686_28_gram909_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram909_run0.bind (run row27686Orientation.signs 16 0x63b8b39898b6987396718621762163219740914086b961a590a3987396738273))).map Grid.toRows)
private def box27686_28_gram909_run32 : Option (Grid 12) := box27686_28_gram909_run32Rows.map Grid.ofRows
private theorem box27686_28_gram909_run32_eq : (box27686_28_gram909_run0.bind (run row27686Orientation.signs 16 0x63b8b39898b6987396718621762163219740914086b961a590a3987396738273)) = box27686_28_gram909_run32 := by decide +kernel

private theorem box27686_28_gram909_run : box27686_28_gram908_left.bind (run row27686Orientation.signs 48 0x63b8b39898b6987396718621762163219740914086b961a590a398739673827321737692635296714031a62132a0a9409740914043a761a5a67587a392a381a390a3a27352732173a65391436352403192a032a05273a0735371437170316320) = box27686_28_gram909_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x63b8b39898b6987396718621762163219740914086b961a590a398739673827321737692635296714031a62132a0a9409740914043a761a5a67587a392a381a390a3a27352732173a65391436352403192a032a05273a0735371437170316320 box27686_28_gram909_run0_eq (box27686_28_gram909_run32_eq)

def box27686_28_gram909 : Tree 12 := .close 48 0x63b8b39898b6987396718621762163219740914086b961a590a398739673827321737692635296714031a62132a0a9409740914043a761a5a67587a392a381a390a3a27352732173a65391436352403192a032a05273a0735371437170316320
private theorem box27686_28_gram909_checked : box27686_28_gram909.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram908_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram909_run (by decide +kernel)

private def box27686_28_gram910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram908_right.bind (run row27686Orientation.signs 32 0x96b898b698739671862176219740914086b961a581a390a39873967382739143635296714031a621762132a0974043a761a5a27352732173a653769263525371403192a032a09670a9409740a67587a375a392a390a3a2735273a073607263715371437170316320))).map Grid.toRows)
private def box27686_28_gram910_run0 : Option (Grid 12) := box27686_28_gram910_run0Rows.map Grid.ofRows
private theorem box27686_28_gram910_run0_eq : (box27686_28_gram908_right.bind (run row27686Orientation.signs 32 0x96b898b698739671862176219740914086b961a581a390a39873967382739143635296714031a621762132a0974043a761a5a27352732173a653769263525371403192a032a09670a9409740a67587a375a392a390a3a2735273a073607263715371437170316320)) = box27686_28_gram910_run0 := by decide +kernel

private def box27686_28_gram910_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram910_run0.bind (run row27686Orientation.signs 20 0x96b898b698739671862176219740914086b961a581a390a39873967382739143635296714031a621))).map Grid.toRows)
private def box27686_28_gram910_run32 : Option (Grid 12) := box27686_28_gram910_run32Rows.map Grid.ofRows
private theorem box27686_28_gram910_run32_eq : (box27686_28_gram910_run0.bind (run row27686Orientation.signs 20 0x96b898b698739671862176219740914086b961a581a390a39873967382739143635296714031a621)) = box27686_28_gram910_run32 := by decide +kernel

private theorem box27686_28_gram910_run : box27686_28_gram908_right.bind (run row27686Orientation.signs 52 0x96b898b698739671862176219740914086b961a581a390a39873967382739143635296714031a621762132a0974043a761a5a27352732173a653769263525371403192a032a09670a9409740a67587a375a392a390a3a2735273a073607263715371437170316320) = box27686_28_gram910_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x96b898b698739671862176219740914086b961a581a390a39873967382739143635296714031a621762132a0974043a761a5a27352732173a653769263525371403192a032a09670a9409740a67587a375a392a390a3a2735273a073607263715371437170316320 box27686_28_gram910_run0_eq (box27686_28_gram910_run32_eq)

def box27686_28_gram910 : Tree 12 := .close 52 0x96b898b698739671862176219740914086b961a581a390a39873967382739143635296714031a621762132a0974043a761a5a27352732173a653769263525371403192a032a09670a9409740a67587a375a392a390a3a2735273a073607263715371437170316320
private theorem box27686_28_gram910_checked : box27686_28_gram910.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram908_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram910_run (by decide +kernel)

def box27686_28_gram908 : Tree 12 := .split 38 0x7692605232a092a3a273527332a0a27392a032a0a940974090a3a273503132a0a94075a390a3a273537132a0a94075a390a3a273a031403132a0a94043a75371a341a273a07375a1a471a341 3 7 (15074752960754) box27686_28_gram909 box27686_28_gram910
private theorem box27686_28_gram908_checked : box27686_28_gram908.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram902_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram908_run box27686_28_gram908_left_eq box27686_28_gram908_right_eq box27686_28_gram909_checked box27686_28_gram910_checked

def box27686_28_gram902 : Tree 12 := .split 13 0x98408493847197314031981084a780739143a471637143717031 1 10 (151987267514819) box27686_28_gram903 box27686_28_gram908
private theorem box27686_28_gram902_checked : box27686_28_gram902.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram901_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram902_run box27686_28_gram902_left_eq box27686_28_gram902_right_eq box27686_28_gram903_checked box27686_28_gram908_checked

private def box27686_28_gram911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram901_right.bind (run row27686Orientation.signs 13 0x75a363725371a3414031327084a787a175a1a471637143717031))).map Grid.toRows)
private def box27686_28_gram911_run0 : Option (Grid 12) := box27686_28_gram911_run0Rows.map Grid.ofRows
private theorem box27686_28_gram911_run0_eq : (box27686_28_gram901_right.bind (run row27686Orientation.signs 13 0x75a363725371a3414031327084a787a175a1a471637143717031)) = box27686_28_gram911_run0 := by decide +kernel

private theorem box27686_28_gram911_run : box27686_28_gram901_right.bind (run row27686Orientation.signs 13 0x75a363725371a3414031327084a787a175a1a471637143717031) = box27686_28_gram911_run0 :=
  box27686_28_gram911_run0_eq

private def box27686_28_gram911_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram911_run0 0 0 1 10 (151987267514819) false).map Grid.toRows)
private def box27686_28_gram911_left : Option (Grid 12) := box27686_28_gram911_leftRows.map Grid.ofRows
private theorem box27686_28_gram911_left_eq : splitChild? row27686Orientation.signs box27686_28_gram911_run0 0 0 1 10 (151987267514819) false = box27686_28_gram911_left := by decide +kernel

private def box27686_28_gram911_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram911_run0 0 0 1 10 (151987267514819) true).map Grid.toRows)
private def box27686_28_gram911_right : Option (Grid 12) := box27686_28_gram911_rightRows.map Grid.ofRows
private theorem box27686_28_gram911_right_eq : splitChild? row27686Orientation.signs box27686_28_gram911_run0 0 0 1 10 (151987267514819) true = box27686_28_gram911_right := by decide +kernel

private def box27686_28_gram912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram911_left.bind (run row27686Orientation.signs 23 0xa2735273a051503132a0a940984084715371a0515031632087a375a360525371a341a27352738073507375a1a471))).map Grid.toRows)
private def box27686_28_gram912_run0 : Option (Grid 12) := box27686_28_gram912_run0Rows.map Grid.ofRows
private theorem box27686_28_gram912_run0_eq : (box27686_28_gram911_left.bind (run row27686Orientation.signs 23 0xa2735273a051503132a0a940984084715371a0515031632087a375a360525371a341a27352738073507375a1a471)) = box27686_28_gram912_run0 := by decide +kernel

private theorem box27686_28_gram912_run : box27686_28_gram911_left.bind (run row27686Orientation.signs 23 0xa2735273a051503132a0a940984084715371a0515031632087a375a360525371a341a27352738073507375a1a471) = box27686_28_gram912_run0 :=
  box27686_28_gram912_run0_eq

private def box27686_28_gram912_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram912_run0 0 0 3 7 (15074752960754) false).map Grid.toRows)
private def box27686_28_gram912_left : Option (Grid 12) := box27686_28_gram912_leftRows.map Grid.ofRows
private theorem box27686_28_gram912_left_eq : splitChild? row27686Orientation.signs box27686_28_gram912_run0 0 0 3 7 (15074752960754) false = box27686_28_gram912_left := by decide +kernel

private def box27686_28_gram912_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram912_run0 0 0 3 7 (15074752960754) true).map Grid.toRows)
private def box27686_28_gram912_right : Option (Grid 12) := box27686_28_gram912_rightRows.map Grid.ofRows
private theorem box27686_28_gram912_right_eq : splitChild? row27686Orientation.signs box27686_28_gram912_run0 0 0 3 7 (15074752960754) true = box27686_28_gram912_right := by decide +kernel

private def box27686_28_gram913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram912_left.bind (run row27686Orientation.signs 32 0x7693967397537692637297629562769196b898b661a586b996b898b69671a6218621762186b996b861a592a38173217387a19671a6218621762186b961a59671a621762132a061a59873a273827381732173769287a1a62192a032a09740914061a590a3a27381732173a051a62132a0a94061a587a392a390a3a2732173a0735073a653635287a15371a051a34140313270a940984097a375a390a3849352738073507391435371437170313270))).map Grid.toRows)
private def box27686_28_gram913_run0 : Option (Grid 12) := box27686_28_gram913_run0Rows.map Grid.ofRows
private theorem box27686_28_gram913_run0_eq : (box27686_28_gram912_left.bind (run row27686Orientation.signs 32 0x7693967397537692637297629562769196b898b661a586b996b898b69671a6218621762186b996b861a592a38173217387a19671a6218621762186b961a59671a621762132a061a59873a273827381732173769287a1a62192a032a09740914061a590a3a27381732173a051a62132a0a94061a587a392a390a3a2732173a0735073a653635287a15371a051a34140313270a940984097a375a390a3849352738073507391435371437170313270)) = box27686_28_gram913_run0 := by decide +kernel

private def box27686_28_gram913_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram913_run0.bind (run row27686Orientation.signs 32 0x7693967397537692637297629562769196b898b661a586b996b898b69671a6218621762186b996b861a592a38173217387a19671a6218621762186b961a59671a621762132a061a59873a273827381732173769287a1a62192a032a09740914061a590a3a27381732173a051a621))).map Grid.toRows)
private def box27686_28_gram913_run32 : Option (Grid 12) := box27686_28_gram913_run32Rows.map Grid.ofRows
private theorem box27686_28_gram913_run32_eq : (box27686_28_gram913_run0.bind (run row27686Orientation.signs 32 0x7693967397537692637297629562769196b898b661a586b996b898b69671a6218621762186b996b861a592a38173217387a19671a6218621762186b961a59671a621762132a061a59873a273827381732173769287a1a62192a032a09740914061a590a3a27381732173a051a621)) = box27686_28_gram913_run32 := by decide +kernel

private def box27686_28_gram913_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram913_run32.bind (run row27686Orientation.signs 23 0x7693967397537692637297629562769196b898b661a586b996b898b69671a6218621762186b996b861a592a38173))).map Grid.toRows)
private def box27686_28_gram913_run64 : Option (Grid 12) := box27686_28_gram913_run64Rows.map Grid.ofRows
private theorem box27686_28_gram913_run64_eq : (box27686_28_gram913_run32.bind (run row27686Orientation.signs 23 0x7693967397537692637297629562769196b898b661a586b996b898b69671a6218621762186b996b861a592a38173)) = box27686_28_gram913_run64 := by decide +kernel

private theorem box27686_28_gram913_run : box27686_28_gram912_left.bind (run row27686Orientation.signs 87 0x7693967397537692637297629562769196b898b661a586b996b898b69671a6218621762186b996b861a592a38173217387a19671a6218621762186b961a59671a621762132a061a59873a273827381732173769287a1a62192a032a09740914061a590a3a27381732173a051a62132a0a94061a587a392a390a3a2732173a0735073a653635287a15371a051a34140313270a940984097a375a390a3849352738073507391435371437170313270) = box27686_28_gram913_run64 :=
  run_from_eq row27686Orientation.signs 32 55 0x7693967397537692637297629562769196b898b661a586b996b898b69671a6218621762186b996b861a592a38173217387a19671a6218621762186b961a59671a621762132a061a59873a273827381732173769287a1a62192a032a09740914061a590a3a27381732173a051a62132a0a94061a587a392a390a3a2732173a0735073a653635287a15371a051a34140313270a940984097a375a390a3849352738073507391435371437170313270 box27686_28_gram913_run0_eq (run_from_eq row27686Orientation.signs 32 23 0x7693967397537692637297629562769196b898b661a586b996b898b69671a6218621762186b996b861a592a38173217387a19671a6218621762186b961a59671a621762132a061a59873a273827381732173769287a1a62192a032a09740914061a590a3a27381732173a051a621 box27686_28_gram913_run32_eq (box27686_28_gram913_run64_eq))

def box27686_28_gram913 : Tree 12 := .close 87 0x7693967397537692637297629562769196b898b661a586b996b898b69671a6218621762186b996b861a592a38173217387a19671a6218621762186b961a59671a621762132a061a59873a273827381732173769287a1a62192a032a09740914061a590a3a27381732173a051a62132a0a94061a587a392a390a3a2732173a0735073a653635287a15371a051a34140313270a940984097a375a390a3849352738073507391435371437170313270
private theorem box27686_28_gram913_checked : box27686_28_gram913.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram912_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram913_run (by decide +kernel)

private def box27686_28_gram914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram912_right.bind (run row27686Orientation.signs 32 0x86919681986186b996b898b661a59671a621862186b996b898b661a59671a6218621762186b996b861a59671a6218621762186b961a59873817387a19671a62176219740914061a590a38173769287a182a1a621a9409840974061a592a390a38493a2738273817321734031a62192a03270a94061a597a387a3a2732173a073a6539143635253714371703132a0))).map Grid.toRows)
private def box27686_28_gram914_run0 : Option (Grid 12) := box27686_28_gram914_run0Rows.map Grid.ofRows
private theorem box27686_28_gram914_run0_eq : (box27686_28_gram912_right.bind (run row27686Orientation.signs 32 0x86919681986186b996b898b661a59671a621862186b996b898b661a59671a6218621762186b996b861a59671a6218621762186b961a59873817387a19671a62176219740914061a590a38173769287a182a1a621a9409840974061a592a390a38493a2738273817321734031a62192a03270a94061a597a387a3a2732173a073a6539143635253714371703132a0)) = box27686_28_gram914_run0 := by decide +kernel

private def box27686_28_gram914_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram914_run0.bind (run row27686Orientation.signs 32 0x86919681986186b996b898b661a59671a621862186b996b898b661a59671a6218621762186b996b861a59671a6218621762186b961a59873817387a19671a62176219740914061a590a381737692))).map Grid.toRows)
private def box27686_28_gram914_run32 : Option (Grid 12) := box27686_28_gram914_run32Rows.map Grid.ofRows
private theorem box27686_28_gram914_run32_eq : (box27686_28_gram914_run0.bind (run row27686Orientation.signs 32 0x86919681986186b996b898b661a59671a621862186b996b898b661a59671a6218621762186b996b861a59671a6218621762186b961a59873817387a19671a62176219740914061a590a381737692)) = box27686_28_gram914_run32 := by decide +kernel

private def box27686_28_gram914_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram914_run32.bind (run row27686Orientation.signs 7 0x86919681986186b996b898b661a5))).map Grid.toRows)
private def box27686_28_gram914_run64 : Option (Grid 12) := box27686_28_gram914_run64Rows.map Grid.ofRows
private theorem box27686_28_gram914_run64_eq : (box27686_28_gram914_run32.bind (run row27686Orientation.signs 7 0x86919681986186b996b898b661a5)) = box27686_28_gram914_run64 := by decide +kernel

private theorem box27686_28_gram914_run : box27686_28_gram912_right.bind (run row27686Orientation.signs 71 0x86919681986186b996b898b661a59671a621862186b996b898b661a59671a6218621762186b996b861a59671a6218621762186b961a59873817387a19671a62176219740914061a590a38173769287a182a1a621a9409840974061a592a390a38493a2738273817321734031a62192a03270a94061a597a387a3a2732173a073a6539143635253714371703132a0) = box27686_28_gram914_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x86919681986186b996b898b661a59671a621862186b996b898b661a59671a6218621762186b996b861a59671a6218621762186b961a59873817387a19671a62176219740914061a590a38173769287a182a1a621a9409840974061a592a390a38493a2738273817321734031a62192a03270a94061a597a387a3a2732173a073a6539143635253714371703132a0 box27686_28_gram914_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x86919681986186b996b898b661a59671a621862186b996b898b661a59671a6218621762186b996b861a59671a6218621762186b961a59873817387a19671a62176219740914061a590a381737692 box27686_28_gram914_run32_eq (box27686_28_gram914_run64_eq))

def box27686_28_gram914 : Tree 12 := .close 71 0x86919681986186b996b898b661a59671a621862186b996b898b661a59671a6218621762186b996b861a59671a6218621762186b961a59873817387a19671a62176219740914061a590a38173769287a182a1a621a9409840974061a592a390a38493a2738273817321734031a62192a03270a94061a597a387a3a2732173a073a6539143635253714371703132a0
private theorem box27686_28_gram914_checked : box27686_28_gram914.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram912_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram914_run (by decide +kernel)

def box27686_28_gram912 : Tree 12 := .split 23 0xa2735273a051503132a0a940984084715371a0515031632087a375a360525371a341a27352738073507375a1a471 3 7 (15074752960754) box27686_28_gram913 box27686_28_gram914
private theorem box27686_28_gram912_checked : box27686_28_gram912.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram911_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram912_run box27686_28_gram912_left_eq box27686_28_gram912_right_eq box27686_28_gram913_checked box27686_28_gram914_checked

private def box27686_28_gram915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram911_right.bind (run row27686Orientation.signs 32 0x9754549397539562965254715371954096b898b692a390a3a273956296525031862192a032a0a9409840954086b961a596a375a392a390a380a38493a27382735273217395626352847154715371a03150314031a62196a092a032a0a940984043a761a5a67587a375a392a381a390a380a38493a27352732173a0738073a6536352605287a184715371a341a031403132a0a940984084a743a787a375a381a380a3a2735273a073507387a175a1a471a341a031))).map Grid.toRows)
private def box27686_28_gram915_run0 : Option (Grid 12) := box27686_28_gram915_run0Rows.map Grid.ofRows
private theorem box27686_28_gram915_run0_eq : (box27686_28_gram911_right.bind (run row27686Orientation.signs 32 0x9754549397539562965254715371954096b898b692a390a3a273956296525031862192a032a0a9409840954086b961a596a375a392a390a380a38493a27382735273217395626352847154715371a03150314031a62196a092a032a0a940984043a761a5a67587a375a392a381a390a380a38493a27352732173a0738073a6536352605287a184715371a341a031403132a0a940984084a743a787a375a381a380a3a2735273a073507387a175a1a471a341a031)) = box27686_28_gram915_run0 := by decide +kernel

private def box27686_28_gram915_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram915_run0.bind (run row27686Orientation.signs 32 0x9754549397539562965254715371954096b898b692a390a3a273956296525031862192a032a0a9409840954086b961a596a375a392a390a380a38493a27382735273217395626352847154715371a03150314031a62196a092a032a0a940984043a761a5a67587a375a392a381a390a380a38493))).map Grid.toRows)
private def box27686_28_gram915_run32 : Option (Grid 12) := box27686_28_gram915_run32Rows.map Grid.ofRows
private theorem box27686_28_gram915_run32_eq : (box27686_28_gram915_run0.bind (run row27686Orientation.signs 32 0x9754549397539562965254715371954096b898b692a390a3a273956296525031862192a032a0a9409840954086b961a596a375a392a390a380a38493a27382735273217395626352847154715371a03150314031a62196a092a032a0a940984043a761a5a67587a375a392a381a390a380a38493)) = box27686_28_gram915_run32 := by decide +kernel

private def box27686_28_gram915_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram915_run32.bind (run row27686Orientation.signs 26 0x9754549397539562965254715371954096b898b692a390a3a273956296525031862192a032a0a9409840954086b961a596a375a3))).map Grid.toRows)
private def box27686_28_gram915_run64 : Option (Grid 12) := box27686_28_gram915_run64Rows.map Grid.ofRows
private theorem box27686_28_gram915_run64_eq : (box27686_28_gram915_run32.bind (run row27686Orientation.signs 26 0x9754549397539562965254715371954096b898b692a390a3a273956296525031862192a032a0a9409840954086b961a596a375a3)) = box27686_28_gram915_run64 := by decide +kernel

private theorem box27686_28_gram915_run : box27686_28_gram911_right.bind (run row27686Orientation.signs 90 0x9754549397539562965254715371954096b898b692a390a3a273956296525031862192a032a0a9409840954086b961a596a375a392a390a380a38493a27382735273217395626352847154715371a03150314031a62196a092a032a0a940984043a761a5a67587a375a392a381a390a380a38493a27352732173a0738073a6536352605287a184715371a341a031403132a0a940984084a743a787a375a381a380a3a2735273a073507387a175a1a471a341a031) = box27686_28_gram915_run64 :=
  run_from_eq row27686Orientation.signs 32 58 0x9754549397539562965254715371954096b898b692a390a3a273956296525031862192a032a0a9409840954086b961a596a375a392a390a380a38493a27382735273217395626352847154715371a03150314031a62196a092a032a0a940984043a761a5a67587a375a392a381a390a380a38493a27352732173a0738073a6536352605287a184715371a341a031403132a0a940984084a743a787a375a381a380a3a2735273a073507387a175a1a471a341a031 box27686_28_gram915_run0_eq (run_from_eq row27686Orientation.signs 32 26 0x9754549397539562965254715371954096b898b692a390a3a273956296525031862192a032a0a9409840954086b961a596a375a392a390a380a38493a27382735273217395626352847154715371a03150314031a62196a092a032a0a940984043a761a5a67587a375a392a381a390a380a38493 box27686_28_gram915_run32_eq (box27686_28_gram915_run64_eq))

def box27686_28_gram915 : Tree 12 := .close 90 0x9754549397539562965254715371954096b898b692a390a3a273956296525031862192a032a0a9409840954086b961a596a375a392a390a380a38493a27382735273217395626352847154715371a03150314031a62196a092a032a0a940984043a761a5a67587a375a392a381a390a380a38493a27352732173a0738073a6536352605287a184715371a341a031403132a0a940984084a743a787a375a381a380a3a2735273a073507387a175a1a471a341a031
private theorem box27686_28_gram915_checked : box27686_28_gram915.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram911_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram915_run (by decide +kernel)

def box27686_28_gram911 : Tree 12 := .split 13 0x75a363725371a3414031327084a787a175a1a471637143717031 1 10 (151987267514819) box27686_28_gram912 box27686_28_gram915
private theorem box27686_28_gram911_checked : box27686_28_gram911.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram901_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram911_run box27686_28_gram911_left_eq box27686_28_gram911_right_eq box27686_28_gram912_checked box27686_28_gram915_checked

def box27686_28_gram901 : Tree 12 := .split 3 0x87a3a3414371 1 7 (-85142843986939) box27686_28_gram902 box27686_28_gram911
theorem box27686_28_gram901_checked : box27686_28_gram901.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram885_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram901_run box27686_28_gram901_left_eq box27686_28_gram901_right_eq box27686_28_gram902_checked box27686_28_gram911_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
