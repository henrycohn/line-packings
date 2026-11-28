module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_20_gram1193_run : box27686_20_gram1179_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram1179_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram1179_right

private def box27686_20_gram1193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1179_right 0 0 1 7 (-81674856769581) false).map Grid.toRows)
private def box27686_20_gram1193_left : Option (Grid 12) := box27686_20_gram1193_leftRows.map Grid.ofRows
private theorem box27686_20_gram1193_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1179_right 0 0 1 7 (-81674856769581) false = box27686_20_gram1193_left := by decide +kernel

private def box27686_20_gram1193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1179_right 0 0 1 7 (-81674856769581) true).map Grid.toRows)
private def box27686_20_gram1193_right : Option (Grid 12) := box27686_20_gram1193_rightRows.map Grid.ofRows
private theorem box27686_20_gram1193_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1179_right 0 0 1 7 (-81674856769581) true = box27686_20_gram1193_right := by decide +kernel

private def box27686_20_gram1194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1193_left.bind (run row27686Orientation.signs 13 0x98408493984084a7807387a3a34140315073a471437197317031))).map Grid.toRows)
private def box27686_20_gram1194_run0 : Option (Grid 12) := box27686_20_gram1194_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1194_run0_eq : (box27686_20_gram1193_left.bind (run row27686Orientation.signs 13 0x98408493984084a7807387a3a34140315073a471437197317031)) = box27686_20_gram1194_run0 := by decide +kernel

private theorem box27686_20_gram1194_run : box27686_20_gram1193_left.bind (run row27686Orientation.signs 13 0x98408493984084a7807387a3a34140315073a471437197317031) = box27686_20_gram1194_run0 :=
  box27686_20_gram1194_run0_eq

private def box27686_20_gram1194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1194_run0 0 0 1 10 (150397822255976) false).map Grid.toRows)
private def box27686_20_gram1194_left : Option (Grid 12) := box27686_20_gram1194_leftRows.map Grid.ofRows
private theorem box27686_20_gram1194_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1194_run0 0 0 1 10 (150397822255976) false = box27686_20_gram1194_left := by decide +kernel

private def box27686_20_gram1194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1194_run0 0 0 1 10 (150397822255976) true).map Grid.toRows)
private def box27686_20_gram1194_right : Option (Grid 12) := box27686_20_gram1194_rightRows.map Grid.ofRows
private theorem box27686_20_gram1194_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1194_run0 0 0 1 10 (150397822255976) true = box27686_20_gram1194_right := by decide +kernel

private def box27686_20_gram1195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1194_left.bind (run row27686Orientation.signs 8 0xa94090a3a341a940a07375a1a471a051))).map Grid.toRows)
private def box27686_20_gram1195_run0 : Option (Grid 12) := box27686_20_gram1195_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1195_run0_eq : (box27686_20_gram1194_left.bind (run row27686Orientation.signs 8 0xa94090a3a341a940a07375a1a471a051)) = box27686_20_gram1195_run0 := by decide +kernel

private theorem box27686_20_gram1195_run : box27686_20_gram1194_left.bind (run row27686Orientation.signs 8 0xa94090a3a341a940a07375a1a471a051) = box27686_20_gram1195_run0 :=
  box27686_20_gram1195_run0_eq

private def box27686_20_gram1195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1195_run0 0 0 3 7 (35407152952787) false).map Grid.toRows)
private def box27686_20_gram1195_left : Option (Grid 12) := box27686_20_gram1195_leftRows.map Grid.ofRows
private theorem box27686_20_gram1195_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1195_run0 0 0 3 7 (35407152952787) false = box27686_20_gram1195_left := by decide +kernel

private def box27686_20_gram1195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1195_run0 0 0 3 7 (35407152952787) true).map Grid.toRows)
private def box27686_20_gram1195_right : Option (Grid 12) := box27686_20_gram1195_rightRows.map Grid.ofRows
private theorem box27686_20_gram1195_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1195_run0 0 0 3 7 (35407152952787) true = box27686_20_gram1195_right := by decide +kernel

private def box27686_20_gram1196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1195_left.bind (run row27686Orientation.signs 32 0x529696a5a693a983a3829562967182617621632186b996b896a561a596719571a621862161a5819398738273a65376929672635292a0a9409740914097a387a392a390a38793a9839873a27352732173a073a34140313270974097a387a391436372a3715371437170313270))).map Grid.toRows)
private def box27686_20_gram1196_run0 : Option (Grid 12) := box27686_20_gram1196_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1196_run0_eq : (box27686_20_gram1195_left.bind (run row27686Orientation.signs 32 0x529696a5a693a983a3829562967182617621632186b996b896a561a596719571a621862161a5819398738273a65376929672635292a0a9409740914097a387a392a390a38793a9839873a27352732173a073a34140313270974097a387a391436372a3715371437170313270)) = box27686_20_gram1196_run0 := by decide +kernel

private def box27686_20_gram1196_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1196_run0.bind (run row27686Orientation.signs 22 0x529696a5a693a983a3829562967182617621632186b996b896a561a596719571a621862161a5819398738273))).map Grid.toRows)
private def box27686_20_gram1196_run32 : Option (Grid 12) := box27686_20_gram1196_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1196_run32_eq : (box27686_20_gram1196_run0.bind (run row27686Orientation.signs 22 0x529696a5a693a983a3829562967182617621632186b996b896a561a596719571a621862161a5819398738273)) = box27686_20_gram1196_run32 := by decide +kernel

private theorem box27686_20_gram1196_run : box27686_20_gram1195_left.bind (run row27686Orientation.signs 54 0x529696a5a693a983a3829562967182617621632186b996b896a561a596719571a621862161a5819398738273a65376929672635292a0a9409740914097a387a392a390a38793a9839873a27352732173a073a34140313270974097a387a391436372a3715371437170313270) = box27686_20_gram1196_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x529696a5a693a983a3829562967182617621632186b996b896a561a596719571a621862161a5819398738273a65376929672635292a0a9409740914097a387a392a390a38793a9839873a27352732173a073a34140313270974097a387a391436372a3715371437170313270 box27686_20_gram1196_run0_eq (box27686_20_gram1196_run32_eq)

def box27686_20_gram1196 : Tree 12 := .close 54 0x529696a5a693a983a3829562967182617621632186b996b896a561a596719571a621862161a5819398738273a65376929672635292a0a9409740914097a387a392a390a38793a9839873a27352732173a073a34140313270974097a387a391436372a3715371437170313270
private theorem box27686_20_gram1196_checked : box27686_20_gram1196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1195_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1196_run (by decide +kernel)

private def box27686_20_gram1197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1195_right.bind (run row27686Orientation.signs 32 0x608280726072768160818261862186b996b896a561a5819398738273807396729571a6218621a9409740914061a597a387a392a390a38193a9839873a27382732173a073a65376926352a341403192a03270a9409740914097a387a390a3a983a2735273a07391436372a3715371437170313270))).map Grid.toRows)
private def box27686_20_gram1197_run0 : Option (Grid 12) := box27686_20_gram1197_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1197_run0_eq : (box27686_20_gram1195_right.bind (run row27686Orientation.signs 32 0x608280726072768160818261862186b996b896a561a5819398738273807396729571a6218621a9409740914061a597a387a392a390a38193a9839873a27382732173a073a65376926352a341403192a03270a9409740914097a387a390a3a983a2735273a07391436372a3715371437170313270)) = box27686_20_gram1197_run0 := by decide +kernel

private def box27686_20_gram1197_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1197_run0.bind (run row27686Orientation.signs 26 0x608280726072768160818261862186b996b896a561a5819398738273807396729571a6218621a9409740914061a597a387a392a3))).map Grid.toRows)
private def box27686_20_gram1197_run32 : Option (Grid 12) := box27686_20_gram1197_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1197_run32_eq : (box27686_20_gram1197_run0.bind (run row27686Orientation.signs 26 0x608280726072768160818261862186b996b896a561a5819398738273807396729571a6218621a9409740914061a597a387a392a3)) = box27686_20_gram1197_run32 := by decide +kernel

private theorem box27686_20_gram1197_run : box27686_20_gram1195_right.bind (run row27686Orientation.signs 58 0x608280726072768160818261862186b996b896a561a5819398738273807396729571a6218621a9409740914061a597a387a392a390a38193a9839873a27382732173a073a65376926352a341403192a03270a9409740914097a387a390a3a983a2735273a07391436372a3715371437170313270) = box27686_20_gram1197_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x608280726072768160818261862186b996b896a561a5819398738273807396729571a6218621a9409740914061a597a387a392a390a38193a9839873a27382732173a073a65376926352a341403192a03270a9409740914097a387a390a3a983a2735273a07391436372a3715371437170313270 box27686_20_gram1197_run0_eq (box27686_20_gram1197_run32_eq)

def box27686_20_gram1197 : Tree 12 := .close 58 0x608280726072768160818261862186b996b896a561a5819398738273807396729571a6218621a9409740914061a597a387a392a390a38193a9839873a27382732173a073a65376926352a341403192a03270a9409740914097a387a390a3a983a2735273a07391436372a3715371437170313270
private theorem box27686_20_gram1197_checked : box27686_20_gram1197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1195_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1197_run (by decide +kernel)

def box27686_20_gram1195 : Tree 12 := .split 8 0xa94090a3a341a940a07375a1a471a051 3 7 (35407152952787) box27686_20_gram1196 box27686_20_gram1197
private theorem box27686_20_gram1195_checked : box27686_20_gram1195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1194_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1195_run box27686_20_gram1195_left_eq box27686_20_gram1195_right_eq box27686_20_gram1196_checked box27686_20_gram1197_checked

private def box27686_20_gram1198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1194_right.bind (run row27686Orientation.signs 15 0x76a2403132a043a790a3a273537132a0a940a675a27375a1a471a051a341))).map Grid.toRows)
private def box27686_20_gram1198_run0 : Option (Grid 12) := box27686_20_gram1198_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1198_run0_eq : (box27686_20_gram1194_right.bind (run row27686Orientation.signs 15 0x76a2403132a043a790a3a273537132a0a940a675a27375a1a471a051a341)) = box27686_20_gram1198_run0 := by decide +kernel

private theorem box27686_20_gram1198_run : box27686_20_gram1194_right.bind (run row27686Orientation.signs 15 0x76a2403132a043a790a3a273537132a0a940a675a27375a1a471a051a341) = box27686_20_gram1198_run0 :=
  box27686_20_gram1198_run0_eq

private def box27686_20_gram1198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1198_run0 0 0 3 7 (35407152952787) false).map Grid.toRows)
private def box27686_20_gram1198_left : Option (Grid 12) := box27686_20_gram1198_leftRows.map Grid.ofRows
private theorem box27686_20_gram1198_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1198_run0 0 0 3 7 (35407152952787) false = box27686_20_gram1198_left := by decide +kernel

private def box27686_20_gram1198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1198_run0 0 0 3 7 (35407152952787) true).map Grid.toRows)
private def box27686_20_gram1198_right : Option (Grid 12) := box27686_20_gram1198_rightRows.map Grid.ofRows
private theorem box27686_20_gram1198_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1198_run0 0 0 3 7 (35407152952787) true = box27686_20_gram1198_right := by decide +kernel

private def box27686_20_gram1199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1198_left.bind (run row27686Orientation.signs 31 0x96b898b696718621762161a5819398738273914376a2a6219740914043a761a587a390a3a2732173a6536352a3413270a94043a75273a073637270313270))).map Grid.toRows)
private def box27686_20_gram1199_run0 : Option (Grid 12) := box27686_20_gram1199_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1199_run0_eq : (box27686_20_gram1198_left.bind (run row27686Orientation.signs 31 0x96b898b696718621762161a5819398738273914376a2a6219740914043a761a587a390a3a2732173a6536352a3413270a94043a75273a073637270313270)) = box27686_20_gram1199_run0 := by decide +kernel

private theorem box27686_20_gram1199_run : box27686_20_gram1198_left.bind (run row27686Orientation.signs 31 0x96b898b696718621762161a5819398738273914376a2a6219740914043a761a587a390a3a2732173a6536352a3413270a94043a75273a073637270313270) = box27686_20_gram1199_run0 :=
  box27686_20_gram1199_run0_eq

def box27686_20_gram1199 : Tree 12 := .close 31 0x96b898b696718621762161a5819398738273914376a2a6219740914043a761a587a390a3a2732173a6536352a3413270a94043a75273a073637270313270
private theorem box27686_20_gram1199_checked : box27686_20_gram1199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1198_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1199_run (by decide +kernel)

private def box27686_20_gram1200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1198_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996a561a5819398739573914376a296729571a621a9409740914061a592a390a3a27382732173a073a6536352a34140313270a94043a787a35273a073637253717031))).map Grid.toRows)
private def box27686_20_gram1200_run0 : Option (Grid 12) := box27686_20_gram1200_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1200_run0_eq : (box27686_20_gram1198_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996a561a5819398739573914376a296729571a621a9409740914061a592a390a3a27382732173a073a6536352a34140313270a94043a787a35273a073637253717031)) = box27686_20_gram1200_run0 := by decide +kernel

private def box27686_20_gram1200_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1200_run0.bind (run row27686Orientation.signs 6 0x98b696718621762186b996a5))).map Grid.toRows)
private def box27686_20_gram1200_run32 : Option (Grid 12) := box27686_20_gram1200_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1200_run32_eq : (box27686_20_gram1200_run0.bind (run row27686Orientation.signs 6 0x98b696718621762186b996a5)) = box27686_20_gram1200_run32 := by decide +kernel

private theorem box27686_20_gram1200_run : box27686_20_gram1198_right.bind (run row27686Orientation.signs 38 0x98b696718621762186b996a561a5819398739573914376a296729571a621a9409740914061a592a390a3a27382732173a073a6536352a34140313270a94043a787a35273a073637253717031) = box27686_20_gram1200_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x98b696718621762186b996a561a5819398739573914376a296729571a621a9409740914061a592a390a3a27382732173a073a6536352a34140313270a94043a787a35273a073637253717031 box27686_20_gram1200_run0_eq (box27686_20_gram1200_run32_eq)

def box27686_20_gram1200 : Tree 12 := .close 38 0x98b696718621762186b996a561a5819398739573914376a296729571a621a9409740914061a592a390a3a27382732173a073a6536352a34140313270a94043a787a35273a073637253717031
private theorem box27686_20_gram1200_checked : box27686_20_gram1200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1198_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1200_run (by decide +kernel)

def box27686_20_gram1198 : Tree 12 := .split 15 0x76a2403132a043a790a3a273537132a0a940a675a27375a1a471a051a341 3 7 (35407152952787) box27686_20_gram1199 box27686_20_gram1200
private theorem box27686_20_gram1198_checked : box27686_20_gram1198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1194_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1198_run box27686_20_gram1198_left_eq box27686_20_gram1198_right_eq box27686_20_gram1199_checked box27686_20_gram1200_checked

def box27686_20_gram1194 : Tree 12 := .split 13 0x98408493984084a7807387a3a34140315073a471437197317031 1 10 (150397822255976) box27686_20_gram1195 box27686_20_gram1198
private theorem box27686_20_gram1194_checked : box27686_20_gram1194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1193_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1194_run box27686_20_gram1194_left_eq box27686_20_gram1194_right_eq box27686_20_gram1195_checked box27686_20_gram1198_checked

private def box27686_20_gram1201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1193_right.bind (run row27686Orientation.signs 14 0x21735073637253719731503140313270914375a1a471537143717031))).map Grid.toRows)
private def box27686_20_gram1201_run0 : Option (Grid 12) := box27686_20_gram1201_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1201_run0_eq : (box27686_20_gram1193_right.bind (run row27686Orientation.signs 14 0x21735073637253719731503140313270914375a1a471537143717031)) = box27686_20_gram1201_run0 := by decide +kernel

private theorem box27686_20_gram1201_run : box27686_20_gram1193_right.bind (run row27686Orientation.signs 14 0x21735073637253719731503140313270914375a1a471537143717031) = box27686_20_gram1201_run0 :=
  box27686_20_gram1201_run0_eq

private def box27686_20_gram1201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1201_run0 0 0 1 10 (150397822255976) false).map Grid.toRows)
private def box27686_20_gram1201_left : Option (Grid 12) := box27686_20_gram1201_leftRows.map Grid.ofRows
private theorem box27686_20_gram1201_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1201_run0 0 0 1 10 (150397822255976) false = box27686_20_gram1201_left := by decide +kernel

private def box27686_20_gram1201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1201_run0 0 0 1 10 (150397822255976) true).map Grid.toRows)
private def box27686_20_gram1201_right : Option (Grid 12) := box27686_20_gram1201_rightRows.map Grid.ofRows
private theorem box27686_20_gram1201_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1201_run0 0 0 1 10 (150397822255976) true = box27686_20_gram1201_right := by decide +kernel

private def box27686_20_gram1202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1201_left.bind (run row27686Orientation.signs 32 0x86b961a59671a621762161a5a62161a5a62161a5a62198409740914061a590a3849376a2a621a940984061a590a3a62161a5827380738471a0515031a621a94061a587a3a273a65363525371a34184a787a35273a07387a175a1a471a371a051a341))).map Grid.toRows)
private def box27686_20_gram1202_run0 : Option (Grid 12) := box27686_20_gram1202_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1202_run0_eq : (box27686_20_gram1201_left.bind (run row27686Orientation.signs 32 0x86b961a59671a621762161a5a62161a5a62161a5a62198409740914061a590a3849376a2a621a940984061a590a3a62161a5827380738471a0515031a621a94061a587a3a273a65363525371a34184a787a35273a07387a175a1a471a371a051a341)) = box27686_20_gram1202_run0 := by decide +kernel

private def box27686_20_gram1202_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1202_run0.bind (run row27686Orientation.signs 17 0x86b961a59671a621762161a5a62161a5a62161a5a62198409740914061a590a38493))).map Grid.toRows)
private def box27686_20_gram1202_run32 : Option (Grid 12) := box27686_20_gram1202_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1202_run32_eq : (box27686_20_gram1202_run0.bind (run row27686Orientation.signs 17 0x86b961a59671a621762161a5a62161a5a62161a5a62198409740914061a590a38493)) = box27686_20_gram1202_run32 := by decide +kernel

private theorem box27686_20_gram1202_run : box27686_20_gram1201_left.bind (run row27686Orientation.signs 49 0x86b961a59671a621762161a5a62161a5a62161a5a62198409740914061a590a3849376a2a621a940984061a590a3a62161a5827380738471a0515031a621a94061a587a3a273a65363525371a34184a787a35273a07387a175a1a471a371a051a341) = box27686_20_gram1202_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x86b961a59671a621762161a5a62161a5a62161a5a62198409740914061a590a3849376a2a621a940984061a590a3a62161a5827380738471a0515031a621a94061a587a3a273a65363525371a34184a787a35273a07387a175a1a471a371a051a341 box27686_20_gram1202_run0_eq (box27686_20_gram1202_run32_eq)

private def box27686_20_gram1202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1202_run32 0 0 3 7 (35407152952787) false).map Grid.toRows)
private def box27686_20_gram1202_left : Option (Grid 12) := box27686_20_gram1202_leftRows.map Grid.ofRows
private theorem box27686_20_gram1202_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1202_run32 0 0 3 7 (35407152952787) false = box27686_20_gram1202_left := by decide +kernel

private def box27686_20_gram1202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1202_run32 0 0 3 7 (35407152952787) true).map Grid.toRows)
private def box27686_20_gram1202_right : Option (Grid 12) := box27686_20_gram1202_rightRows.map Grid.ofRows
private theorem box27686_20_gram1202_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1202_run32 0 0 3 7 (35407152952787) true = box27686_20_gram1202_right := by decide +kernel

private def box27686_20_gram1203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1202_left.bind (run row27686Orientation.signs 31 0x98b696718621762186b996b898b661a59873827321739671a621862176213270974086b987a3a2738273217391439671a371437182619731703186213270))).map Grid.toRows)
private def box27686_20_gram1203_run0 : Option (Grid 12) := box27686_20_gram1203_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1203_run0_eq : (box27686_20_gram1202_left.bind (run row27686Orientation.signs 31 0x98b696718621762186b996b898b661a59873827321739671a621862176213270974086b987a3a2738273217391439671a371437182619731703186213270)) = box27686_20_gram1203_run0 := by decide +kernel

private theorem box27686_20_gram1203_run : box27686_20_gram1202_left.bind (run row27686Orientation.signs 31 0x98b696718621762186b996b898b661a59873827321739671a621862176213270974086b987a3a2738273217391439671a371437182619731703186213270) = box27686_20_gram1203_run0 :=
  box27686_20_gram1203_run0_eq

def box27686_20_gram1203 : Tree 12 := .close 31 0x98b696718621762186b996b898b661a59873827321739671a621862176213270974086b987a3a2738273217391439671a371437182619731703186213270
private theorem box27686_20_gram1203_checked : box27686_20_gram1203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1202_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1203_run (by decide +kernel)

private def box27686_20_gram1204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1202_right.bind (run row27686Orientation.signs 32 0x529696a5a693a983a38295629671957182619731a6217621632192a0a9409740914086b996b898b661a592a390a3a9839873a273827352732173914396714031a621862176213270a94098409740914086b943a761a587a390a3a983a27382732173a073807391439671a3715371437182617031a621862176213270))).map Grid.toRows)
private def box27686_20_gram1204_run0 : Option (Grid 12) := box27686_20_gram1204_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1204_run0_eq : (box27686_20_gram1202_right.bind (run row27686Orientation.signs 32 0x529696a5a693a983a38295629671957182619731a6217621632192a0a9409740914086b996b898b661a592a390a3a9839873a273827352732173914396714031a621862176213270a94098409740914086b943a761a587a390a3a983a27382732173a073807391439671a3715371437182617031a621862176213270)) = box27686_20_gram1204_run0 := by decide +kernel

private def box27686_20_gram1204_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1204_run0.bind (run row27686Orientation.signs 30 0x529696a5a693a983a38295629671957182619731a6217621632192a0a9409740914086b996b898b661a592a390a3a9839873a2738273527321739143))).map Grid.toRows)
private def box27686_20_gram1204_run32 : Option (Grid 12) := box27686_20_gram1204_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1204_run32_eq : (box27686_20_gram1204_run0.bind (run row27686Orientation.signs 30 0x529696a5a693a983a38295629671957182619731a6217621632192a0a9409740914086b996b898b661a592a390a3a9839873a2738273527321739143)) = box27686_20_gram1204_run32 := by decide +kernel

private theorem box27686_20_gram1204_run : box27686_20_gram1202_right.bind (run row27686Orientation.signs 62 0x529696a5a693a983a38295629671957182619731a6217621632192a0a9409740914086b996b898b661a592a390a3a9839873a273827352732173914396714031a621862176213270a94098409740914086b943a761a587a390a3a983a27382732173a073807391439671a3715371437182617031a621862176213270) = box27686_20_gram1204_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x529696a5a693a983a38295629671957182619731a6217621632192a0a9409740914086b996b898b661a592a390a3a9839873a273827352732173914396714031a621862176213270a94098409740914086b943a761a587a390a3a983a27382732173a073807391439671a3715371437182617031a621862176213270 box27686_20_gram1204_run0_eq (box27686_20_gram1204_run32_eq)

def box27686_20_gram1204 : Tree 12 := .close 62 0x529696a5a693a983a38295629671957182619731a6217621632192a0a9409740914086b996b898b661a592a390a3a9839873a273827352732173914396714031a621862176213270a94098409740914086b943a761a587a390a3a983a27382732173a073807391439671a3715371437182617031a621862176213270
private theorem box27686_20_gram1204_checked : box27686_20_gram1204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1202_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1204_run (by decide +kernel)

def box27686_20_gram1202 : Tree 12 := .split 49 0x86b961a59671a621762161a5a62161a5a62161a5a62198409740914061a590a3849376a2a621a940984061a590a3a62161a5827380738471a0515031a621a94061a587a3a273a65363525371a34184a787a35273a07387a175a1a471a371a051a341 3 7 (35407152952787) box27686_20_gram1203 box27686_20_gram1204
private theorem box27686_20_gram1202_checked : box27686_20_gram1202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1201_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1202_run box27686_20_gram1202_left_eq box27686_20_gram1202_right_eq box27686_20_gram1203_checked box27686_20_gram1204_checked

private def box27686_20_gram1205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1201_right.bind (run row27686Orientation.signs 32 0x826186b996b898b661a59873827321739671a651a6218621762132a09740914086b961a590a39873a27382732173914382a1967197314031a621762132a0a9409740914043a761a587a390a3a273217391437692a051a34150314031a62192a032a0a9409840974043a761a592a390a3a27321738073a653635284715371a341403132a0a94084a743a7a67587a3a2735273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_20_gram1205_run0 : Option (Grid 12) := box27686_20_gram1205_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1205_run0_eq : (box27686_20_gram1201_right.bind (run row27686Orientation.signs 32 0x826186b996b898b661a59873827321739671a651a6218621762132a09740914086b961a590a39873a27382732173914382a1967197314031a621762132a0a9409740914043a761a587a390a3a273217391437692a051a34150314031a62192a032a0a9409840974043a761a592a390a3a27321738073a653635284715371a341403132a0a94084a743a7a67587a3a2735273a07375a1a471a051a341)) = box27686_20_gram1205_run0 := by decide +kernel

private def box27686_20_gram1205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1205_run0.bind (run row27686Orientation.signs 32 0x826186b996b898b661a59873827321739671a651a6218621762132a09740914086b961a590a39873a27382732173914382a1967197314031a621762132a0a9409740914043a761a587a390a3a273217391437692a051a34150314031))).map Grid.toRows)
private def box27686_20_gram1205_run32 : Option (Grid 12) := box27686_20_gram1205_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1205_run32_eq : (box27686_20_gram1205_run0.bind (run row27686Orientation.signs 32 0x826186b996b898b661a59873827321739671a651a6218621762132a09740914086b961a590a39873a27382732173914382a1967197314031a621762132a0a9409740914043a761a587a390a3a273217391437692a051a34150314031)) = box27686_20_gram1205_run32 := by decide +kernel

private def box27686_20_gram1205_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1205_run32.bind (run row27686Orientation.signs 14 0x826186b996b898b661a59873827321739671a651a6218621762132a0))).map Grid.toRows)
private def box27686_20_gram1205_run64 : Option (Grid 12) := box27686_20_gram1205_run64Rows.map Grid.ofRows
private theorem box27686_20_gram1205_run64_eq : (box27686_20_gram1205_run32.bind (run row27686Orientation.signs 14 0x826186b996b898b661a59873827321739671a651a6218621762132a0)) = box27686_20_gram1205_run64 := by decide +kernel

private theorem box27686_20_gram1205_run : box27686_20_gram1201_right.bind (run row27686Orientation.signs 78 0x826186b996b898b661a59873827321739671a651a6218621762132a09740914086b961a590a39873a27382732173914382a1967197314031a621762132a0a9409740914043a761a587a390a3a273217391437692a051a34150314031a62192a032a0a9409840974043a761a592a390a3a27321738073a653635284715371a341403132a0a94084a743a7a67587a3a2735273a07375a1a471a051a341) = box27686_20_gram1205_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x826186b996b898b661a59873827321739671a651a6218621762132a09740914086b961a590a39873a27382732173914382a1967197314031a621762132a0a9409740914043a761a587a390a3a273217391437692a051a34150314031a62192a032a0a9409840974043a761a592a390a3a27321738073a653635284715371a341403132a0a94084a743a7a67587a3a2735273a07375a1a471a051a341 box27686_20_gram1205_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x826186b996b898b661a59873827321739671a651a6218621762132a09740914086b961a590a39873a27382732173914382a1967197314031a621762132a0a9409740914043a761a587a390a3a273217391437692a051a34150314031 box27686_20_gram1205_run32_eq (box27686_20_gram1205_run64_eq))

def box27686_20_gram1205 : Tree 12 := .close 78 0x826186b996b898b661a59873827321739671a651a6218621762132a09740914086b961a590a39873a27382732173914382a1967197314031a621762132a0a9409740914043a761a587a390a3a273217391437692a051a34150314031a62192a032a0a9409840974043a761a592a390a3a27321738073a653635284715371a341403132a0a94084a743a7a67587a3a2735273a07375a1a471a051a341
private theorem box27686_20_gram1205_checked : box27686_20_gram1205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1201_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1205_run (by decide +kernel)

def box27686_20_gram1201 : Tree 12 := .split 14 0x21735073637253719731503140313270914375a1a471537143717031 1 10 (150397822255976) box27686_20_gram1202 box27686_20_gram1205
private theorem box27686_20_gram1201_checked : box27686_20_gram1201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1193_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1201_run box27686_20_gram1201_left_eq box27686_20_gram1201_right_eq box27686_20_gram1202_checked box27686_20_gram1205_checked

def box27686_20_gram1193 : Tree 12 := .split 0 0x0 1 7 (-81674856769581) box27686_20_gram1194 box27686_20_gram1201
theorem box27686_20_gram1193_checked : box27686_20_gram1193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1179_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1193_run box27686_20_gram1193_left_eq box27686_20_gram1193_right_eq box27686_20_gram1194_checked box27686_20_gram1201_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
