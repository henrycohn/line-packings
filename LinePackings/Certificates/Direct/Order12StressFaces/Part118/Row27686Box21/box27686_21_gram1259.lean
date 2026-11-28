module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_21_gram1259_run : box27686_21_gram1245_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1245_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1245_right

private def box27686_21_gram1259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1245_right 0 0 1 7 (-82107188418115) false).map Grid.toRows)
private def box27686_21_gram1259_left : Option (Grid 12) := box27686_21_gram1259_leftRows.map Grid.ofRows
private theorem box27686_21_gram1259_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1245_right 0 0 1 7 (-82107188418115) false = box27686_21_gram1259_left := by decide +kernel

private def box27686_21_gram1259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1245_right 0 0 1 7 (-82107188418115) true).map Grid.toRows)
private def box27686_21_gram1259_right : Option (Grid 12) := box27686_21_gram1259_rightRows.map Grid.ofRows
private theorem box27686_21_gram1259_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1245_right 0 0 1 7 (-82107188418115) true = box27686_21_gram1259_right := by decide +kernel

private def box27686_21_gram1260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1259_left.bind (run row27686Orientation.signs 13 0x98408493984084a7807387a3a34140315073a471437197317031))).map Grid.toRows)
private def box27686_21_gram1260_run0 : Option (Grid 12) := box27686_21_gram1260_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1260_run0_eq : (box27686_21_gram1259_left.bind (run row27686Orientation.signs 13 0x98408493984084a7807387a3a34140315073a471437197317031)) = box27686_21_gram1260_run0 := by decide +kernel

private theorem box27686_21_gram1260_run : box27686_21_gram1259_left.bind (run row27686Orientation.signs 13 0x98408493984084a7807387a3a34140315073a471437197317031) = box27686_21_gram1260_run0 :=
  box27686_21_gram1260_run0_eq

private def box27686_21_gram1260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1260_run0 0 0 1 10 (150695091889019) false).map Grid.toRows)
private def box27686_21_gram1260_left : Option (Grid 12) := box27686_21_gram1260_leftRows.map Grid.ofRows
private theorem box27686_21_gram1260_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1260_run0 0 0 1 10 (150695091889019) false = box27686_21_gram1260_left := by decide +kernel

private def box27686_21_gram1260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1260_run0 0 0 1 10 (150695091889019) true).map Grid.toRows)
private def box27686_21_gram1260_right : Option (Grid 12) := box27686_21_gram1260_rightRows.map Grid.ofRows
private theorem box27686_21_gram1260_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1260_run0 0 0 1 10 (150695091889019) true = box27686_21_gram1260_right := by decide +kernel

private def box27686_21_gram1261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1260_left.bind (run row27686Orientation.signs 6 0xa940a675a07375a1a471a051))).map Grid.toRows)
private def box27686_21_gram1261_run0 : Option (Grid 12) := box27686_21_gram1261_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1261_run0_eq : (box27686_21_gram1260_left.bind (run row27686Orientation.signs 6 0xa940a675a07375a1a471a051)) = box27686_21_gram1261_run0 := by decide +kernel

private theorem box27686_21_gram1261_run : box27686_21_gram1260_left.bind (run row27686Orientation.signs 6 0xa940a675a07375a1a471a051) = box27686_21_gram1261_run0 :=
  box27686_21_gram1261_run0_eq

private def box27686_21_gram1261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1261_run0 0 0 3 7 (35802648702368) false).map Grid.toRows)
private def box27686_21_gram1261_left : Option (Grid 12) := box27686_21_gram1261_leftRows.map Grid.ofRows
private theorem box27686_21_gram1261_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1261_run0 0 0 3 7 (35802648702368) false = box27686_21_gram1261_left := by decide +kernel

private def box27686_21_gram1261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1261_run0 0 0 3 7 (35802648702368) true).map Grid.toRows)
private def box27686_21_gram1261_right : Option (Grid 12) := box27686_21_gram1261_rightRows.map Grid.ofRows
private theorem box27686_21_gram1261_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1261_run0 0 0 3 7 (35802648702368) true = box27686_21_gram1261_right := by decide +kernel

private def box27686_21_gram1262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1261_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762161a582737692a62192a061a5879381939873a65363529740914097a387a392a390a3a983a27352732173a3413270914363725371437170313270))).map Grid.toRows)
private def box27686_21_gram1262_run0 : Option (Grid 12) := box27686_21_gram1262_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1262_run0_eq : (box27686_21_gram1261_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762161a582737692a62192a061a5879381939873a65363529740914097a387a392a390a3a983a27352732173a3413270914363725371437170313270)) = box27686_21_gram1262_run0 := by decide +kernel

private def box27686_21_gram1262_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1262_run0.bind (run row27686Orientation.signs 3 0x86b996b898b6))).map Grid.toRows)
private def box27686_21_gram1262_run32 : Option (Grid 12) := box27686_21_gram1262_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1262_run32_eq : (box27686_21_gram1262_run0.bind (run row27686Orientation.signs 3 0x86b996b898b6)) = box27686_21_gram1262_run32 := by decide +kernel

private theorem box27686_21_gram1262_run : box27686_21_gram1261_left.bind (run row27686Orientation.signs 35 0x86b996b898b696718621762161a582737692a62192a061a5879381939873a65363529740914097a387a392a390a3a983a27352732173a3413270914363725371437170313270) = box27686_21_gram1262_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x86b996b898b696718621762161a582737692a62192a061a5879381939873a65363529740914097a387a392a390a3a983a27352732173a3413270914363725371437170313270 box27686_21_gram1262_run0_eq (box27686_21_gram1262_run32_eq)

def box27686_21_gram1262 : Tree 12 := .close 35 0x86b996b898b696718621762161a582737692a62192a061a5879381939873a65363529740914097a387a392a390a3a983a27352732173a3413270914363725371437170313270
private theorem box27686_21_gram1262_checked : box27686_21_gram1262.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1261_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1262_run (by decide +kernel)

private def box27686_21_gram1263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1261_right.bind (run row27686Orientation.signs 32 0x9761762196b861a5a621862186b961a596a38193978398738273a653769296726352a9409740914087a392a390a38793a9839873a27352732173a0737692a341403192a03270a940974097a387a392a390a3a983a273a07391436372a37163715371437170313270))).map Grid.toRows)
private def box27686_21_gram1263_run0 : Option (Grid 12) := box27686_21_gram1263_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1263_run0_eq : (box27686_21_gram1261_right.bind (run row27686Orientation.signs 32 0x9761762196b861a5a621862186b961a596a38193978398738273a653769296726352a9409740914087a392a390a38793a9839873a27352732173a0737692a341403192a03270a940974097a387a392a390a3a983a273a07391436372a37163715371437170313270)) = box27686_21_gram1263_run0 := by decide +kernel

private def box27686_21_gram1263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1263_run0.bind (run row27686Orientation.signs 20 0x9761762196b861a5a621862186b961a596a38193978398738273a653769296726352a94097409140))).map Grid.toRows)
private def box27686_21_gram1263_run32 : Option (Grid 12) := box27686_21_gram1263_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1263_run32_eq : (box27686_21_gram1263_run0.bind (run row27686Orientation.signs 20 0x9761762196b861a5a621862186b961a596a38193978398738273a653769296726352a94097409140)) = box27686_21_gram1263_run32 := by decide +kernel

private theorem box27686_21_gram1263_run : box27686_21_gram1261_right.bind (run row27686Orientation.signs 52 0x9761762196b861a5a621862186b961a596a38193978398738273a653769296726352a9409740914087a392a390a38793a9839873a27352732173a0737692a341403192a03270a940974097a387a392a390a3a983a273a07391436372a37163715371437170313270) = box27686_21_gram1263_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x9761762196b861a5a621862186b961a596a38193978398738273a653769296726352a9409740914087a392a390a38793a9839873a27352732173a0737692a341403192a03270a940974097a387a392a390a3a983a273a07391436372a37163715371437170313270 box27686_21_gram1263_run0_eq (box27686_21_gram1263_run32_eq)

def box27686_21_gram1263 : Tree 12 := .close 52 0x9761762196b861a5a621862186b961a596a38193978398738273a653769296726352a9409740914087a392a390a38793a9839873a27352732173a0737692a341403192a03270a940974097a387a392a390a3a983a273a07391436372a37163715371437170313270
private theorem box27686_21_gram1263_checked : box27686_21_gram1263.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1261_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1263_run (by decide +kernel)

def box27686_21_gram1261 : Tree 12 := .split 6 0xa940a675a07375a1a471a051 3 7 (35802648702368) box27686_21_gram1262 box27686_21_gram1263
private theorem box27686_21_gram1261_checked : box27686_21_gram1261.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1260_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1261_run box27686_21_gram1261_left_eq box27686_21_gram1261_right_eq box27686_21_gram1262_checked box27686_21_gram1263_checked

private def box27686_21_gram1264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1260_right.bind (run row27686Orientation.signs 19 0x403132a090a3a273a34132a0a94043a790a3a273537132a0a940a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_21_gram1264_run0 : Option (Grid 12) := box27686_21_gram1264_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1264_run0_eq : (box27686_21_gram1260_right.bind (run row27686Orientation.signs 19 0x403132a090a3a273a34132a0a94043a790a3a273537132a0a940a273a07375a1a471a051a341)) = box27686_21_gram1264_run0 := by decide +kernel

private theorem box27686_21_gram1264_run : box27686_21_gram1260_right.bind (run row27686Orientation.signs 19 0x403132a090a3a273a34132a0a94043a790a3a273537132a0a940a273a07375a1a471a051a341) = box27686_21_gram1264_run0 :=
  box27686_21_gram1264_run0_eq

private def box27686_21_gram1264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1264_run0 0 0 3 7 (35802648702368) false).map Grid.toRows)
private def box27686_21_gram1264_left : Option (Grid 12) := box27686_21_gram1264_leftRows.map Grid.ofRows
private theorem box27686_21_gram1264_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1264_run0 0 0 3 7 (35802648702368) false = box27686_21_gram1264_left := by decide +kernel

private def box27686_21_gram1264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1264_run0 0 0 3 7 (35802648702368) true).map Grid.toRows)
private def box27686_21_gram1264_right : Option (Grid 12) := box27686_21_gram1264_rightRows.map Grid.ofRows
private theorem box27686_21_gram1264_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1264_run0 0 0 3 7 (35802648702368) true = box27686_21_gram1264_right := by decide +kernel

private def box27686_21_gram1265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1264_left.bind (run row27686Orientation.signs 32 0x86b996b898b698739671862176219740914061a590a3819398738273914376a2a62143a761a587a3a2732173a6536352a34140313270974052736372437170313270))).map Grid.toRows)
private def box27686_21_gram1265_run0 : Option (Grid 12) := box27686_21_gram1265_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1265_run0_eq : (box27686_21_gram1264_left.bind (run row27686Orientation.signs 32 0x86b996b898b698739671862176219740914061a590a3819398738273914376a2a62143a761a587a3a2732173a6536352a34140313270974052736372437170313270)) = box27686_21_gram1265_run0 := by decide +kernel

private def box27686_21_gram1265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1265_run0.bind (run row27686Orientation.signs 1 0x86b9))).map Grid.toRows)
private def box27686_21_gram1265_run32 : Option (Grid 12) := box27686_21_gram1265_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1265_run32_eq : (box27686_21_gram1265_run0.bind (run row27686Orientation.signs 1 0x86b9)) = box27686_21_gram1265_run32 := by decide +kernel

private theorem box27686_21_gram1265_run : box27686_21_gram1264_left.bind (run row27686Orientation.signs 33 0x86b996b898b698739671862176219740914061a590a3819398738273914376a2a62143a761a587a3a2732173a6536352a34140313270974052736372437170313270) = box27686_21_gram1265_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x86b996b898b698739671862176219740914061a590a3819398738273914376a2a62143a761a587a3a2732173a6536352a34140313270974052736372437170313270 box27686_21_gram1265_run0_eq (box27686_21_gram1265_run32_eq)

def box27686_21_gram1265 : Tree 12 := .close 33 0x86b996b898b698739671862176219740914061a590a3819398738273914376a2a62143a761a587a3a2732173a6536352a34140313270974052736372437170313270
private theorem box27686_21_gram1265_checked : box27686_21_gram1265.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1264_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1265_run (by decide +kernel)

private def box27686_21_gram1266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1264_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6967186217621632186b996a561a581939873957396729571a621a9409740914061a592a390a3a27382732173a653914376926352a341403192a03270a940974043a787a392a3a2735273a073637253717031))).map Grid.toRows)
private def box27686_21_gram1266_run0 : Option (Grid 12) := box27686_21_gram1266_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1266_run0_eq : (box27686_21_gram1264_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6967186217621632186b996a561a581939873957396729571a621a9409740914061a592a390a3a27382732173a653914376926352a341403192a03270a940974043a787a392a3a2735273a073637253717031)) = box27686_21_gram1266_run0 := by decide +kernel

private def box27686_21_gram1266_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1266_run0.bind (run row27686Orientation.signs 12 0x63b8b39898b6967186217621632186b996a561a581939873))).map Grid.toRows)
private def box27686_21_gram1266_run32 : Option (Grid 12) := box27686_21_gram1266_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1266_run32_eq : (box27686_21_gram1266_run0.bind (run row27686Orientation.signs 12 0x63b8b39898b6967186217621632186b996a561a581939873)) = box27686_21_gram1266_run32 := by decide +kernel

private theorem box27686_21_gram1266_run : box27686_21_gram1264_right.bind (run row27686Orientation.signs 44 0x63b8b39898b6967186217621632186b996a561a581939873957396729571a621a9409740914061a592a390a3a27382732173a653914376926352a341403192a03270a940974043a787a392a3a2735273a073637253717031) = box27686_21_gram1266_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x63b8b39898b6967186217621632186b996a561a581939873957396729571a621a9409740914061a592a390a3a27382732173a653914376926352a341403192a03270a940974043a787a392a3a2735273a073637253717031 box27686_21_gram1266_run0_eq (box27686_21_gram1266_run32_eq)

def box27686_21_gram1266 : Tree 12 := .close 44 0x63b8b39898b6967186217621632186b996a561a581939873957396729571a621a9409740914061a592a390a3a27382732173a653914376926352a341403192a03270a940974043a787a392a3a2735273a073637253717031
private theorem box27686_21_gram1266_checked : box27686_21_gram1266.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1264_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1266_run (by decide +kernel)

def box27686_21_gram1264 : Tree 12 := .split 19 0x403132a090a3a273a34132a0a94043a790a3a273537132a0a940a273a07375a1a471a051a341 3 7 (35802648702368) box27686_21_gram1265 box27686_21_gram1266
private theorem box27686_21_gram1264_checked : box27686_21_gram1264.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1260_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1264_run box27686_21_gram1264_left_eq box27686_21_gram1264_right_eq box27686_21_gram1265_checked box27686_21_gram1266_checked

def box27686_21_gram1260 : Tree 12 := .split 13 0x98408493984084a7807387a3a34140315073a471437197317031 1 10 (150695091889019) box27686_21_gram1261 box27686_21_gram1264
private theorem box27686_21_gram1260_checked : box27686_21_gram1260.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1259_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1260_run box27686_21_gram1260_left_eq box27686_21_gram1260_right_eq box27686_21_gram1261_checked box27686_21_gram1264_checked

private def box27686_21_gram1267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1259_right.bind (run row27686Orientation.signs 14 0x21735073637253719731503140313270914375a1a471537143717031))).map Grid.toRows)
private def box27686_21_gram1267_run0 : Option (Grid 12) := box27686_21_gram1267_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1267_run0_eq : (box27686_21_gram1259_right.bind (run row27686Orientation.signs 14 0x21735073637253719731503140313270914375a1a471537143717031)) = box27686_21_gram1267_run0 := by decide +kernel

private theorem box27686_21_gram1267_run : box27686_21_gram1259_right.bind (run row27686Orientation.signs 14 0x21735073637253719731503140313270914375a1a471537143717031) = box27686_21_gram1267_run0 :=
  box27686_21_gram1267_run0_eq

private def box27686_21_gram1267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1267_run0 0 0 1 10 (150695091889019) false).map Grid.toRows)
private def box27686_21_gram1267_left : Option (Grid 12) := box27686_21_gram1267_leftRows.map Grid.ofRows
private theorem box27686_21_gram1267_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1267_run0 0 0 1 10 (150695091889019) false = box27686_21_gram1267_left := by decide +kernel

private def box27686_21_gram1267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1267_run0 0 0 1 10 (150695091889019) true).map Grid.toRows)
private def box27686_21_gram1267_right : Option (Grid 12) := box27686_21_gram1267_rightRows.map Grid.ofRows
private theorem box27686_21_gram1267_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1267_run0 0 0 1 10 (150695091889019) true = box27686_21_gram1267_right := by decide +kernel

private def box27686_21_gram1268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1267_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a576a2a62161a5a62161a5a621a940984061a5a62161a5a2738073a653635284715371a34184a787a35273a07387a175a1a471a371a341))).map Grid.toRows)
private def box27686_21_gram1268_run0 : Option (Grid 12) := box27686_21_gram1268_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1268_run0_eq : (box27686_21_gram1267_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a576a2a62161a5a62161a5a621a940984061a5a62161a5a2738073a653635284715371a34184a787a35273a07387a175a1a471a371a341)) = box27686_21_gram1268_run0 := by decide +kernel

private theorem box27686_21_gram1268_run : box27686_21_gram1267_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a576a2a62161a5a62161a5a621a940984061a5a62161a5a2738073a653635284715371a34184a787a35273a07387a175a1a471a371a341) = box27686_21_gram1268_run0 :=
  box27686_21_gram1268_run0_eq

private def box27686_21_gram1268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1268_run0 0 0 3 7 (35802648702368) false).map Grid.toRows)
private def box27686_21_gram1268_left : Option (Grid 12) := box27686_21_gram1268_leftRows.map Grid.ofRows
private theorem box27686_21_gram1268_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1268_run0 0 0 3 7 (35802648702368) false = box27686_21_gram1268_left := by decide +kernel

private def box27686_21_gram1268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1268_run0 0 0 3 7 (35802648702368) true).map Grid.toRows)
private def box27686_21_gram1268_right : Option (Grid 12) := box27686_21_gram1268_rightRows.map Grid.ofRows
private theorem box27686_21_gram1268_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1268_run0 0 0 3 7 (35802648702368) true = box27686_21_gram1268_right := by decide +kernel

private def box27686_21_gram1269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1268_left.bind (run row27686Orientation.signs 32 0x96b898b6987396719731862176219740914086b961a587a390a398738273217391439671a34197314031a62176213270a94098409740914043a761a587a390a38493a2732173a07380739143a37143717031a6213270))).map Grid.toRows)
private def box27686_21_gram1269_run0 : Option (Grid 12) := box27686_21_gram1269_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1269_run0_eq : (box27686_21_gram1268_left.bind (run row27686Orientation.signs 32 0x96b898b6987396719731862176219740914086b961a587a390a398738273217391439671a34197314031a62176213270a94098409740914043a761a587a390a38493a2732173a07380739143a37143717031a6213270)) = box27686_21_gram1269_run0 := by decide +kernel

private def box27686_21_gram1269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1269_run0.bind (run row27686Orientation.signs 11 0x96b898b6987396719731862176219740914086b961a5))).map Grid.toRows)
private def box27686_21_gram1269_run32 : Option (Grid 12) := box27686_21_gram1269_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1269_run32_eq : (box27686_21_gram1269_run0.bind (run row27686Orientation.signs 11 0x96b898b6987396719731862176219740914086b961a5)) = box27686_21_gram1269_run32 := by decide +kernel

private theorem box27686_21_gram1269_run : box27686_21_gram1268_left.bind (run row27686Orientation.signs 43 0x96b898b6987396719731862176219740914086b961a587a390a398738273217391439671a34197314031a62176213270a94098409740914043a761a587a390a38493a2732173a07380739143a37143717031a6213270) = box27686_21_gram1269_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x96b898b6987396719731862176219740914086b961a587a390a398738273217391439671a34197314031a62176213270a94098409740914043a761a587a390a38493a2732173a07380739143a37143717031a6213270 box27686_21_gram1269_run0_eq (box27686_21_gram1269_run32_eq)

def box27686_21_gram1269 : Tree 12 := .close 43 0x96b898b6987396719731862176219740914086b961a587a390a398738273217391439671a34197314031a62176213270a94098409740914043a761a587a390a38493a2732173a07380739143a37143717031a6213270
private theorem box27686_21_gram1269_checked : box27686_21_gram1269.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1268_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1269_run (by decide +kernel)

private def box27686_21_gram1270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1268_right.bind (run row27686Orientation.signs 32 0x96b898b6987396719731862176219740914086b961a590a398738273217391439671a0514031a62176213270a94098409740914043a787a38493a2732173a07380739143a37143717031))).map Grid.toRows)
private def box27686_21_gram1270_run0 : Option (Grid 12) := box27686_21_gram1270_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1270_run0_eq : (box27686_21_gram1268_right.bind (run row27686Orientation.signs 32 0x96b898b6987396719731862176219740914086b961a590a398738273217391439671a0514031a62176213270a94098409740914043a787a38493a2732173a07380739143a37143717031)) = box27686_21_gram1270_run0 := by decide +kernel

private def box27686_21_gram1270_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1270_run0.bind (run row27686Orientation.signs 5 0x96b898b6987396719731))).map Grid.toRows)
private def box27686_21_gram1270_run32 : Option (Grid 12) := box27686_21_gram1270_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1270_run32_eq : (box27686_21_gram1270_run0.bind (run row27686Orientation.signs 5 0x96b898b6987396719731)) = box27686_21_gram1270_run32 := by decide +kernel

private theorem box27686_21_gram1270_run : box27686_21_gram1268_right.bind (run row27686Orientation.signs 37 0x96b898b6987396719731862176219740914086b961a590a398738273217391439671a0514031a62176213270a94098409740914043a787a38493a2732173a07380739143a37143717031) = box27686_21_gram1270_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x96b898b6987396719731862176219740914086b961a590a398738273217391439671a0514031a62176213270a94098409740914043a787a38493a2732173a07380739143a37143717031 box27686_21_gram1270_run0_eq (box27686_21_gram1270_run32_eq)

def box27686_21_gram1270 : Tree 12 := .close 37 0x96b898b6987396719731862176219740914086b961a590a398738273217391439671a0514031a62176213270a94098409740914043a787a38493a2732173a07380739143a37143717031
private theorem box27686_21_gram1270_checked : box27686_21_gram1270.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1268_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1270_run (by decide +kernel)

def box27686_21_gram1268 : Tree 12 := .split 32 0x61a5a62161a5a62161a576a2a62161a5a62161a5a621a940984061a5a62161a5a2738073a653635284715371a34184a787a35273a07387a175a1a471a371a341 3 7 (35802648702368) box27686_21_gram1269 box27686_21_gram1270
private theorem box27686_21_gram1268_checked : box27686_21_gram1268.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1267_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1268_run box27686_21_gram1268_left_eq box27686_21_gram1268_right_eq box27686_21_gram1269_checked box27686_21_gram1270_checked

private def box27686_21_gram1271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1267_right.bind (run row27686Orientation.signs 32 0x986363727691986186b963b996b8b39898b661a59671a62186217621914086b961a590a39873a27382732173914396719731a621762132a0a9409740914043a761a5a2732173914376929671a3414031a62192a032a09840974043a761a587a392a390a3a27321738073a6537653635284715371a34132a0a94084a743a7a67587a3a2735273a07387a175a1a471a051a341))).map Grid.toRows)
private def box27686_21_gram1271_run0 : Option (Grid 12) := box27686_21_gram1271_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1271_run0_eq : (box27686_21_gram1267_right.bind (run row27686Orientation.signs 32 0x986363727691986186b963b996b8b39898b661a59671a62186217621914086b961a590a39873a27382732173914396719731a621762132a0a9409740914043a761a5a2732173914376929671a3414031a62192a032a09840974043a761a587a392a390a3a27321738073a6537653635284715371a34132a0a94084a743a7a67587a3a2735273a07387a175a1a471a051a341)) = box27686_21_gram1271_run0 := by decide +kernel

private def box27686_21_gram1271_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1271_run0.bind (run row27686Orientation.signs 32 0x986363727691986186b963b996b8b39898b661a59671a62186217621914086b961a590a39873a27382732173914396719731a621762132a0a9409740914043a761a5a2732173914376929671a3414031a621))).map Grid.toRows)
private def box27686_21_gram1271_run32 : Option (Grid 12) := box27686_21_gram1271_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1271_run32_eq : (box27686_21_gram1271_run0.bind (run row27686Orientation.signs 32 0x986363727691986186b963b996b8b39898b661a59671a62186217621914086b961a590a39873a27382732173914396719731a621762132a0a9409740914043a761a5a2732173914376929671a3414031a621)) = box27686_21_gram1271_run32 := by decide +kernel

private def box27686_21_gram1271_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1271_run32.bind (run row27686Orientation.signs 9 0x986363727691986186b963b996b8b39898b6))).map Grid.toRows)
private def box27686_21_gram1271_run64 : Option (Grid 12) := box27686_21_gram1271_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1271_run64_eq : (box27686_21_gram1271_run32.bind (run row27686Orientation.signs 9 0x986363727691986186b963b996b8b39898b6)) = box27686_21_gram1271_run64 := by decide +kernel

private theorem box27686_21_gram1271_run : box27686_21_gram1267_right.bind (run row27686Orientation.signs 73 0x986363727691986186b963b996b8b39898b661a59671a62186217621914086b961a590a39873a27382732173914396719731a621762132a0a9409740914043a761a5a2732173914376929671a3414031a62192a032a09840974043a761a587a392a390a3a27321738073a6537653635284715371a34132a0a94084a743a7a67587a3a2735273a07387a175a1a471a051a341) = box27686_21_gram1271_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x986363727691986186b963b996b8b39898b661a59671a62186217621914086b961a590a39873a27382732173914396719731a621762132a0a9409740914043a761a5a2732173914376929671a3414031a62192a032a09840974043a761a587a392a390a3a27321738073a6537653635284715371a34132a0a94084a743a7a67587a3a2735273a07387a175a1a471a051a341 box27686_21_gram1271_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x986363727691986186b963b996b8b39898b661a59671a62186217621914086b961a590a39873a27382732173914396719731a621762132a0a9409740914043a761a5a2732173914376929671a3414031a621 box27686_21_gram1271_run32_eq (box27686_21_gram1271_run64_eq))

def box27686_21_gram1271 : Tree 12 := .close 73 0x986363727691986186b963b996b8b39898b661a59671a62186217621914086b961a590a39873a27382732173914396719731a621762132a0a9409740914043a761a5a2732173914376929671a3414031a62192a032a09840974043a761a587a392a390a3a27321738073a6537653635284715371a34132a0a94084a743a7a67587a3a2735273a07387a175a1a471a051a341
private theorem box27686_21_gram1271_checked : box27686_21_gram1271.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1267_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1271_run (by decide +kernel)

def box27686_21_gram1267 : Tree 12 := .split 14 0x21735073637253719731503140313270914375a1a471537143717031 1 10 (150695091889019) box27686_21_gram1268 box27686_21_gram1271
private theorem box27686_21_gram1267_checked : box27686_21_gram1267.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1259_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1267_run box27686_21_gram1267_left_eq box27686_21_gram1267_right_eq box27686_21_gram1268_checked box27686_21_gram1271_checked

def box27686_21_gram1259 : Tree 12 := .split 0 0x0 1 7 (-82107188418115) box27686_21_gram1260 box27686_21_gram1267
theorem box27686_21_gram1259_checked : box27686_21_gram1259.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1245_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1259_run box27686_21_gram1259_left_eq box27686_21_gram1259_right_eq box27686_21_gram1260_checked box27686_21_gram1267_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
