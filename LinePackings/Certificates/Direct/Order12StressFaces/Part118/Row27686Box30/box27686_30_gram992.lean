module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram991_left.bind (run row27686Orientation.signs 13 0x98408493847197314031981084a780739143a471637143717031))).map Grid.toRows)
private def box27686_30_gram992_run0 : Option (Grid 12) := box27686_30_gram992_run0Rows.map Grid.ofRows
private theorem box27686_30_gram992_run0_eq : (box27686_30_gram991_left.bind (run row27686Orientation.signs 13 0x98408493847197314031981084a780739143a471637143717031)) = box27686_30_gram992_run0 := by decide +kernel

private theorem box27686_30_gram992_run : box27686_30_gram991_left.bind (run row27686Orientation.signs 13 0x98408493847197314031981084a780739143a471637143717031) = box27686_30_gram992_run0 :=
  box27686_30_gram992_run0_eq

private def box27686_30_gram992_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram992_run0 0 0 1 10 (152108529444469) false).map Grid.toRows)
private def box27686_30_gram992_left : Option (Grid 12) := box27686_30_gram992_leftRows.map Grid.ofRows
private theorem box27686_30_gram992_left_eq : splitChild? row27686Orientation.signs box27686_30_gram992_run0 0 0 1 10 (152108529444469) false = box27686_30_gram992_left := by decide +kernel

private def box27686_30_gram992_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram992_run0 0 0 1 10 (152108529444469) true).map Grid.toRows)
private def box27686_30_gram992_right : Option (Grid 12) := box27686_30_gram992_rightRows.map Grid.ofRows
private theorem box27686_30_gram992_right_eq : splitChild? row27686Orientation.signs box27686_30_gram992_run0 0 0 1 10 (152108529444469) true = box27686_30_gram992_right := by decide +kernel

private def box27686_30_gram993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram992_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_30_gram993_run0 : Option (Grid 12) := box27686_30_gram993_run0Rows.map Grid.ofRows
private theorem box27686_30_gram993_run0_eq : (box27686_30_gram992_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_30_gram993_run0 := by decide +kernel

private theorem box27686_30_gram993_run : box27686_30_gram992_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_30_gram993_run0 :=
  box27686_30_gram993_run0_eq

private def box27686_30_gram993_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram993_run0 0 0 3 7 (15942756206754) false).map Grid.toRows)
private def box27686_30_gram993_left : Option (Grid 12) := box27686_30_gram993_leftRows.map Grid.ofRows
private theorem box27686_30_gram993_left_eq : splitChild? row27686Orientation.signs box27686_30_gram993_run0 0 0 3 7 (15942756206754) false = box27686_30_gram993_left := by decide +kernel

private def box27686_30_gram993_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram993_run0 0 0 3 7 (15942756206754) true).map Grid.toRows)
private def box27686_30_gram993_right : Option (Grid 12) := box27686_30_gram993_rightRows.map Grid.ofRows
private theorem box27686_30_gram993_right_eq : splitChild? row27686Orientation.signs box27686_30_gram993_run0 0 0 3 7 (15942756206754) true = box27686_30_gram993_right := by decide +kernel

private def box27686_30_gram994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram993_left.bind (run row27686Orientation.signs 32 0x61a576a2a62161a5a62161a5a62161a5a621974061a5a621914061a590a39873a6536352a94097406320827381736052503187a390a3a27352732173a0735371a34140313270a94075a3a0739143537143717031))).map Grid.toRows)
private def box27686_30_gram994_run0 : Option (Grid 12) := box27686_30_gram994_run0Rows.map Grid.ofRows
private theorem box27686_30_gram994_run0_eq : (box27686_30_gram993_left.bind (run row27686Orientation.signs 32 0x61a576a2a62161a5a62161a5a62161a5a621974061a5a621914061a590a39873a6536352a94097406320827381736052503187a390a3a27352732173a0735371a34140313270a94075a3a0739143537143717031)) = box27686_30_gram994_run0 := by decide +kernel

private def box27686_30_gram994_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram994_run0.bind (run row27686Orientation.signs 10 0x61a576a2a62161a5a62161a5a62161a5a6219740))).map Grid.toRows)
private def box27686_30_gram994_run32 : Option (Grid 12) := box27686_30_gram994_run32Rows.map Grid.ofRows
private theorem box27686_30_gram994_run32_eq : (box27686_30_gram994_run0.bind (run row27686Orientation.signs 10 0x61a576a2a62161a5a62161a5a62161a5a6219740)) = box27686_30_gram994_run32 := by decide +kernel

private theorem box27686_30_gram994_run : box27686_30_gram993_left.bind (run row27686Orientation.signs 42 0x61a576a2a62161a5a62161a5a62161a5a621974061a5a621914061a590a39873a6536352a94097406320827381736052503187a390a3a27352732173a0735371a34140313270a94075a3a0739143537143717031) = box27686_30_gram994_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x61a576a2a62161a5a62161a5a62161a5a621974061a5a621914061a590a39873a6536352a94097406320827381736052503187a390a3a27352732173a0735371a34140313270a94075a3a0739143537143717031 box27686_30_gram994_run0_eq (box27686_30_gram994_run32_eq)

private def box27686_30_gram994_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram994_run32 0 0 1 7 (-91626854615042) false).map Grid.toRows)
private def box27686_30_gram994_left : Option (Grid 12) := box27686_30_gram994_leftRows.map Grid.ofRows
private theorem box27686_30_gram994_left_eq : splitChild? row27686Orientation.signs box27686_30_gram994_run32 0 0 1 7 (-91626854615042) false = box27686_30_gram994_left := by decide +kernel

private def box27686_30_gram994_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram994_run32 0 0 1 7 (-91626854615042) true).map Grid.toRows)
private def box27686_30_gram994_right : Option (Grid 12) := box27686_30_gram994_rightRows.map Grid.ofRows
private theorem box27686_30_gram994_right_eq : splitChild? row27686Orientation.signs box27686_30_gram994_run32 0 0 1 7 (-91626854615042) true = box27686_30_gram994_right := by decide +kernel

private def box27686_30_gram995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram994_left.bind (run row27686Orientation.signs 32 0x529696719571762192a0a9409740914096b861a592a390a39873a273527321734031a62186213270a940974086b961a590a32173a073914375a19671a471537143717031a621))).map Grid.toRows)
private def box27686_30_gram995_run0 : Option (Grid 12) := box27686_30_gram995_run0Rows.map Grid.ofRows
private theorem box27686_30_gram995_run0_eq : (box27686_30_gram994_left.bind (run row27686Orientation.signs 32 0x529696719571762192a0a9409740914096b861a592a390a39873a273527321734031a62186213270a940974086b961a590a32173a073914375a19671a471537143717031a621)) = box27686_30_gram995_run0 := by decide +kernel

private def box27686_30_gram995_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram995_run0.bind (run row27686Orientation.signs 3 0x529696719571))).map Grid.toRows)
private def box27686_30_gram995_run32 : Option (Grid 12) := box27686_30_gram995_run32Rows.map Grid.ofRows
private theorem box27686_30_gram995_run32_eq : (box27686_30_gram995_run0.bind (run row27686Orientation.signs 3 0x529696719571)) = box27686_30_gram995_run32 := by decide +kernel

private theorem box27686_30_gram995_run : box27686_30_gram994_left.bind (run row27686Orientation.signs 35 0x529696719571762192a0a9409740914096b861a592a390a39873a273527321734031a62186213270a940974086b961a590a32173a073914375a19671a471537143717031a621) = box27686_30_gram995_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x529696719571762192a0a9409740914096b861a592a390a39873a273527321734031a62186213270a940974086b961a590a32173a073914375a19671a471537143717031a621 box27686_30_gram995_run0_eq (box27686_30_gram995_run32_eq)

def box27686_30_gram995 : Tree 12 := .close 35 0x529696719571762192a0a9409740914096b861a592a390a39873a273527321734031a62186213270a940974086b961a590a32173a073914375a19671a471537143717031a621
private theorem box27686_30_gram995_checked : box27686_30_gram995.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram994_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram995_run (by decide +kernel)

private def box27686_30_gram996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram994_right.bind (run row27686Orientation.signs 32 0x926592a35273956296719571762192a0a9409740914096b861a575a392a390a39873a27352732173a0735371a3414031a62186213270a940974086b961a587a375a390a3a27381732173a073914387a175a19671a471a371537143717031a621))).map Grid.toRows)
private def box27686_30_gram996_run0 : Option (Grid 12) := box27686_30_gram996_run0Rows.map Grid.ofRows
private theorem box27686_30_gram996_run0_eq : (box27686_30_gram994_right.bind (run row27686Orientation.signs 32 0x926592a35273956296719571762192a0a9409740914096b861a575a392a390a39873a27352732173a0735371a3414031a62186213270a940974086b961a587a375a390a3a27381732173a073914387a175a19671a471a371537143717031a621)) = box27686_30_gram996_run0 := by decide +kernel

private def box27686_30_gram996_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram996_run0.bind (run row27686Orientation.signs 16 0x926592a35273956296719571762192a0a9409740914096b861a575a392a390a3))).map Grid.toRows)
private def box27686_30_gram996_run32 : Option (Grid 12) := box27686_30_gram996_run32Rows.map Grid.ofRows
private theorem box27686_30_gram996_run32_eq : (box27686_30_gram996_run0.bind (run row27686Orientation.signs 16 0x926592a35273956296719571762192a0a9409740914096b861a575a392a390a3)) = box27686_30_gram996_run32 := by decide +kernel

private theorem box27686_30_gram996_run : box27686_30_gram994_right.bind (run row27686Orientation.signs 48 0x926592a35273956296719571762192a0a9409740914096b861a575a392a390a39873a27352732173a0735371a3414031a62186213270a940974086b961a587a375a390a3a27381732173a073914387a175a19671a471a371537143717031a621) = box27686_30_gram996_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x926592a35273956296719571762192a0a9409740914096b861a575a392a390a39873a27352732173a0735371a3414031a62186213270a940974086b961a587a375a390a3a27381732173a073914387a175a19671a471a371537143717031a621 box27686_30_gram996_run0_eq (box27686_30_gram996_run32_eq)

def box27686_30_gram996 : Tree 12 := .close 48 0x926592a35273956296719571762192a0a9409740914096b861a575a392a390a39873a27352732173a0735371a3414031a62186213270a940974086b961a587a375a390a3a27381732173a073914387a175a19671a471a371537143717031a621
private theorem box27686_30_gram996_checked : box27686_30_gram996.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram994_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram996_run (by decide +kernel)

def box27686_30_gram994 : Tree 12 := .split 42 0x61a576a2a62161a5a62161a5a62161a5a621974061a5a621914061a590a39873a6536352a94097406320827381736052503187a390a3a27352732173a0735371a34140313270a94075a3a0739143537143717031 1 7 (-91626854615042) box27686_30_gram995 box27686_30_gram996
private theorem box27686_30_gram994_checked : box27686_30_gram994.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram993_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram994_run box27686_30_gram994_left_eq box27686_30_gram994_right_eq box27686_30_gram995_checked box27686_30_gram996_checked

private def box27686_30_gram997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram993_right.bind (run row27686Orientation.signs 3 0x637232707031))).map Grid.toRows)
private def box27686_30_gram997_run0 : Option (Grid 12) := box27686_30_gram997_run0Rows.map Grid.ofRows
private theorem box27686_30_gram997_run0_eq : (box27686_30_gram993_right.bind (run row27686Orientation.signs 3 0x637232707031)) = box27686_30_gram997_run0 := by decide +kernel

private theorem box27686_30_gram997_run : box27686_30_gram993_right.bind (run row27686Orientation.signs 3 0x637232707031) = box27686_30_gram997_run0 :=
  box27686_30_gram997_run0_eq

private def box27686_30_gram997_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram997_run0 0 0 1 7 (-91626854615042) false).map Grid.toRows)
private def box27686_30_gram997_left : Option (Grid 12) := box27686_30_gram997_leftRows.map Grid.ofRows
private theorem box27686_30_gram997_left_eq : splitChild? row27686Orientation.signs box27686_30_gram997_run0 0 0 1 7 (-91626854615042) false = box27686_30_gram997_left := by decide +kernel

private def box27686_30_gram997_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram997_run0 0 0 1 7 (-91626854615042) true).map Grid.toRows)
private def box27686_30_gram997_right : Option (Grid 12) := box27686_30_gram997_rightRows.map Grid.ofRows
private theorem box27686_30_gram997_right_eq : splitChild? row27686Orientation.signs box27686_30_gram997_run0 0 0 1 7 (-91626854615042) true = box27686_30_gram997_right := by decide +kernel

private def box27686_30_gram998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram997_left.bind (run row27686Orientation.signs 32 0x98b698739621862192a0a9409740914086b996a561a592a390a381939873827391739571a62132a0a9409740914061a587a3a2732173a073a653904363525371a341403132705273914375a1a471537143717031))).map Grid.toRows)
private def box27686_30_gram998_run0 : Option (Grid 12) := box27686_30_gram998_run0Rows.map Grid.ofRows
private theorem box27686_30_gram998_run0_eq : (box27686_30_gram997_left.bind (run row27686Orientation.signs 32 0x98b698739621862192a0a9409740914086b996a561a592a390a381939873827391739571a62132a0a9409740914061a587a3a2732173a073a653904363525371a341403132705273914375a1a471537143717031)) = box27686_30_gram998_run0 := by decide +kernel

private def box27686_30_gram998_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram998_run0.bind (run row27686Orientation.signs 10 0x98b698739621862192a0a9409740914086b996a5))).map Grid.toRows)
private def box27686_30_gram998_run32 : Option (Grid 12) := box27686_30_gram998_run32Rows.map Grid.ofRows
private theorem box27686_30_gram998_run32_eq : (box27686_30_gram998_run0.bind (run row27686Orientation.signs 10 0x98b698739621862192a0a9409740914086b996a5)) = box27686_30_gram998_run32 := by decide +kernel

private theorem box27686_30_gram998_run : box27686_30_gram997_left.bind (run row27686Orientation.signs 42 0x98b698739621862192a0a9409740914086b996a561a592a390a381939873827391739571a62132a0a9409740914061a587a3a2732173a073a653904363525371a341403132705273914375a1a471537143717031) = box27686_30_gram998_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x98b698739621862192a0a9409740914086b996a561a592a390a381939873827391739571a62132a0a9409740914061a587a3a2732173a073a653904363525371a341403132705273914375a1a471537143717031 box27686_30_gram998_run0_eq (box27686_30_gram998_run32_eq)

def box27686_30_gram998 : Tree 12 := .close 42 0x98b698739621862192a0a9409740914086b996a561a592a390a381939873827391739571a62132a0a9409740914061a587a3a2732173a073a653904363525371a341403132705273914375a1a471537143717031
private theorem box27686_30_gram998_checked : box27686_30_gram998.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram997_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram998_run (by decide +kernel)

private def box27686_30_gram999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram997_right.bind (run row27686Orientation.signs 32 0x98b69621862192a086b996a561a592a38193987382739571a621a9409740914061a587a390a3a2732173a073a6536352a34140313270a9405273a073914375a1a471537143717031))).map Grid.toRows)
private def box27686_30_gram999_run0 : Option (Grid 12) := box27686_30_gram999_run0Rows.map Grid.ofRows
private theorem box27686_30_gram999_run0_eq : (box27686_30_gram997_right.bind (run row27686Orientation.signs 32 0x98b69621862192a086b996a561a592a38193987382739571a621a9409740914061a587a390a3a2732173a073a6536352a34140313270a9405273a073914375a1a471537143717031)) = box27686_30_gram999_run0 := by decide +kernel

private def box27686_30_gram999_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram999_run0.bind (run row27686Orientation.signs 4 0x98b69621862192a0))).map Grid.toRows)
private def box27686_30_gram999_run32 : Option (Grid 12) := box27686_30_gram999_run32Rows.map Grid.ofRows
private theorem box27686_30_gram999_run32_eq : (box27686_30_gram999_run0.bind (run row27686Orientation.signs 4 0x98b69621862192a0)) = box27686_30_gram999_run32 := by decide +kernel

private theorem box27686_30_gram999_run : box27686_30_gram997_right.bind (run row27686Orientation.signs 36 0x98b69621862192a086b996a561a592a38193987382739571a621a9409740914061a587a390a3a2732173a073a6536352a34140313270a9405273a073914375a1a471537143717031) = box27686_30_gram999_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x98b69621862192a086b996a561a592a38193987382739571a621a9409740914061a587a390a3a2732173a073a6536352a34140313270a9405273a073914375a1a471537143717031 box27686_30_gram999_run0_eq (box27686_30_gram999_run32_eq)

def box27686_30_gram999 : Tree 12 := .close 36 0x98b69621862192a086b996a561a592a38193987382739571a621a9409740914061a587a390a3a2732173a073a6536352a34140313270a9405273a073914375a1a471537143717031
private theorem box27686_30_gram999_checked : box27686_30_gram999.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram997_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram999_run (by decide +kernel)

def box27686_30_gram997 : Tree 12 := .split 3 0x637232707031 1 7 (-91626854615042) box27686_30_gram998 box27686_30_gram999
private theorem box27686_30_gram997_checked : box27686_30_gram997.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram993_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram997_run box27686_30_gram997_left_eq box27686_30_gram997_right_eq box27686_30_gram998_checked box27686_30_gram999_checked

def box27686_30_gram993 : Tree 12 := .split 2 0x75a1a471 3 7 (15942756206754) box27686_30_gram994 box27686_30_gram997
private theorem box27686_30_gram993_checked : box27686_30_gram993.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram992_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram993_run box27686_30_gram993_left_eq box27686_30_gram993_right_eq box27686_30_gram994_checked box27686_30_gram997_checked

private def box27686_30_gram1000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram992_right.bind (run row27686Orientation.signs 19 0x32a0a940a27332a075a390a3a27332a0a940a2735371a341a03132a0a273a07375a1a471a341))).map Grid.toRows)
private def box27686_30_gram1000_run0 : Option (Grid 12) := box27686_30_gram1000_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1000_run0_eq : (box27686_30_gram992_right.bind (run row27686Orientation.signs 19 0x32a0a940a27332a075a390a3a27332a0a940a2735371a341a03132a0a273a07375a1a471a341)) = box27686_30_gram1000_run0 := by decide +kernel

private theorem box27686_30_gram1000_run : box27686_30_gram992_right.bind (run row27686Orientation.signs 19 0x32a0a940a27332a075a390a3a27332a0a940a2735371a341a03132a0a273a07375a1a471a341) = box27686_30_gram1000_run0 :=
  box27686_30_gram1000_run0_eq

private def box27686_30_gram1000_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1000_run0 0 0 3 7 (15942756206754) false).map Grid.toRows)
private def box27686_30_gram1000_left : Option (Grid 12) := box27686_30_gram1000_leftRows.map Grid.ofRows
private theorem box27686_30_gram1000_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1000_run0 0 0 3 7 (15942756206754) false = box27686_30_gram1000_left := by decide +kernel

private def box27686_30_gram1000_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1000_run0 0 0 3 7 (15942756206754) true).map Grid.toRows)
private def box27686_30_gram1000_right : Option (Grid 12) := box27686_30_gram1000_rightRows.map Grid.ofRows
private theorem box27686_30_gram1000_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1000_run0 0 0 3 7 (15942756206754) true = box27686_30_gram1000_right := by decide +kernel

private def box27686_30_gram1001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1000_left.bind (run row27686Orientation.signs 32 0x7631769063a960a996b898b661a59652605296715031a6218621914086b961a596a392a398739573a273827352732173a653914376926352537132a09670a9409740632043a7a67587a375a392a381a390a3a2735273a073769260525371a3415031403192a032a0a940974075a392a390a3a2735273a073537143717031))).map Grid.toRows)
private def box27686_30_gram1001_run0 : Option (Grid 12) := box27686_30_gram1001_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1001_run0_eq : (box27686_30_gram1000_left.bind (run row27686Orientation.signs 32 0x7631769063a960a996b898b661a59652605296715031a6218621914086b961a596a392a398739573a273827352732173a653914376926352537132a09670a9409740632043a7a67587a375a392a381a390a3a2735273a073769260525371a3415031403192a032a0a940974075a392a390a3a2735273a073537143717031)) = box27686_30_gram1001_run0 := by decide +kernel

private def box27686_30_gram1001_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1001_run0.bind (run row27686Orientation.signs 31 0x7631769063a960a996b898b661a59652605296715031a6218621914086b961a596a392a398739573a273827352732173a653914376926352537132a09670))).map Grid.toRows)
private def box27686_30_gram1001_run32 : Option (Grid 12) := box27686_30_gram1001_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1001_run32_eq : (box27686_30_gram1001_run0.bind (run row27686Orientation.signs 31 0x7631769063a960a996b898b661a59652605296715031a6218621914086b961a596a392a398739573a273827352732173a653914376926352537132a09670)) = box27686_30_gram1001_run32 := by decide +kernel

private theorem box27686_30_gram1001_run : box27686_30_gram1000_left.bind (run row27686Orientation.signs 63 0x7631769063a960a996b898b661a59652605296715031a6218621914086b961a596a392a398739573a273827352732173a653914376926352537132a09670a9409740632043a7a67587a375a392a381a390a3a2735273a073769260525371a3415031403192a032a0a940974075a392a390a3a2735273a073537143717031) = box27686_30_gram1001_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x7631769063a960a996b898b661a59652605296715031a6218621914086b961a596a392a398739573a273827352732173a653914376926352537132a09670a9409740632043a7a67587a375a392a381a390a3a2735273a073769260525371a3415031403192a032a0a940974075a392a390a3a2735273a073537143717031 box27686_30_gram1001_run0_eq (box27686_30_gram1001_run32_eq)

def box27686_30_gram1001 : Tree 12 := .close 63 0x7631769063a960a996b898b661a59652605296715031a6218621914086b961a596a392a398739573a273827352732173a653914376926352537132a09670a9409740632043a7a67587a375a392a381a390a3a2735273a073769260525371a3415031403192a032a0a940974075a392a390a3a2735273a073537143717031
private theorem box27686_30_gram1001_checked : box27686_30_gram1001.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1000_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1001_run (by decide +kernel)

private def box27686_30_gram1002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1000_right.bind (run row27686Orientation.signs 32 0x7631769063a960a996b898b661a5605296715031a62186217621a9409740914086b961a581a390a398739673a273827352732173769263529671a62192a032a0a940974061a5a67587a375a392a390a3a27352732173a6539143769263525371403192a032a0a940974043a775a392a3a2735273a0736372637153717031))).map Grid.toRows)
private def box27686_30_gram1002_run0 : Option (Grid 12) := box27686_30_gram1002_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1002_run0_eq : (box27686_30_gram1000_right.bind (run row27686Orientation.signs 32 0x7631769063a960a996b898b661a5605296715031a62186217621a9409740914086b961a581a390a398739673a273827352732173769263529671a62192a032a0a940974061a5a67587a375a392a390a3a27352732173a6539143769263525371403192a032a0a940974043a775a392a3a2735273a0736372637153717031)) = box27686_30_gram1002_run0 := by decide +kernel

private def box27686_30_gram1002_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1002_run0.bind (run row27686Orientation.signs 31 0x7631769063a960a996b898b661a5605296715031a62186217621a9409740914086b961a581a390a398739673a273827352732173769263529671a62192a0))).map Grid.toRows)
private def box27686_30_gram1002_run32 : Option (Grid 12) := box27686_30_gram1002_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1002_run32_eq : (box27686_30_gram1002_run0.bind (run row27686Orientation.signs 31 0x7631769063a960a996b898b661a5605296715031a62186217621a9409740914086b961a581a390a398739673a273827352732173769263529671a62192a0)) = box27686_30_gram1002_run32 := by decide +kernel

private theorem box27686_30_gram1002_run : box27686_30_gram1000_right.bind (run row27686Orientation.signs 63 0x7631769063a960a996b898b661a5605296715031a62186217621a9409740914086b961a581a390a398739673a273827352732173769263529671a62192a032a0a940974061a5a67587a375a392a390a3a27352732173a6539143769263525371403192a032a0a940974043a775a392a3a2735273a0736372637153717031) = box27686_30_gram1002_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x7631769063a960a996b898b661a5605296715031a62186217621a9409740914086b961a581a390a398739673a273827352732173769263529671a62192a032a0a940974061a5a67587a375a392a390a3a27352732173a6539143769263525371403192a032a0a940974043a775a392a3a2735273a0736372637153717031 box27686_30_gram1002_run0_eq (box27686_30_gram1002_run32_eq)

def box27686_30_gram1002 : Tree 12 := .close 63 0x7631769063a960a996b898b661a5605296715031a62186217621a9409740914086b961a581a390a398739673a273827352732173769263529671a62192a032a0a940974061a5a67587a375a392a390a3a27352732173a6539143769263525371403192a032a0a940974043a775a392a3a2735273a0736372637153717031
private theorem box27686_30_gram1002_checked : box27686_30_gram1002.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1000_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1002_run (by decide +kernel)

def box27686_30_gram1000 : Tree 12 := .split 19 0x32a0a940a27332a075a390a3a27332a0a940a2735371a341a03132a0a273a07375a1a471a341 3 7 (15942756206754) box27686_30_gram1001 box27686_30_gram1002
private theorem box27686_30_gram1000_checked : box27686_30_gram1000.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram992_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1000_run box27686_30_gram1000_left_eq box27686_30_gram1000_right_eq box27686_30_gram1001_checked box27686_30_gram1002_checked

def box27686_30_gram992 : Tree 12 := .split 13 0x98408493847197314031981084a780739143a471637143717031 1 10 (152108529444469) box27686_30_gram993 box27686_30_gram1000
theorem box27686_30_gram992_checked : box27686_30_gram992.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram991_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram992_run box27686_30_gram992_left_eq box27686_30_gram992_right_eq box27686_30_gram993_checked box27686_30_gram1000_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
