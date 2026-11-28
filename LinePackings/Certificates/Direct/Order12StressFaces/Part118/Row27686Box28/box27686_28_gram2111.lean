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
private def box27686_28_gram2111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2110_left.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
private def box27686_28_gram2111_run0 : Option (Grid 12) := box27686_28_gram2111_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2111_run0_eq : (box27686_28_gram2110_left.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_28_gram2111_run0 := by decide +kernel

private theorem box27686_28_gram2111_run : box27686_28_gram2110_left.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_28_gram2111_run0 :=
  box27686_28_gram2111_run0_eq

private def box27686_28_gram2111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2111_run0 0 0 1 10 (152780222060810) false).map Grid.toRows)
private def box27686_28_gram2111_left : Option (Grid 12) := box27686_28_gram2111_leftRows.map Grid.ofRows
private theorem box27686_28_gram2111_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2111_run0 0 0 1 10 (152780222060810) false = box27686_28_gram2111_left := by decide +kernel

private def box27686_28_gram2111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2111_run0 0 0 1 10 (152780222060810) true).map Grid.toRows)
private def box27686_28_gram2111_right : Option (Grid 12) := box27686_28_gram2111_rightRows.map Grid.ofRows
private theorem box27686_28_gram2111_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2111_run0 0 0 1 10 (152780222060810) true = box27686_28_gram2111_right := by decide +kernel

private theorem box27686_28_gram2112_run : box27686_28_gram2111_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2111_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2111_left

private def box27686_28_gram2112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2111_left 0 0 1 7 (-84321838097613) false).map Grid.toRows)
private def box27686_28_gram2112_left : Option (Grid 12) := box27686_28_gram2112_leftRows.map Grid.ofRows
private theorem box27686_28_gram2112_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2111_left 0 0 1 7 (-84321838097613) false = box27686_28_gram2112_left := by decide +kernel

private def box27686_28_gram2112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2111_left 0 0 1 7 (-84321838097613) true).map Grid.toRows)
private def box27686_28_gram2112_right : Option (Grid 12) := box27686_28_gram2112_rightRows.map Grid.ofRows
private theorem box27686_28_gram2112_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2111_left 0 0 1 7 (-84321838097613) true = box27686_28_gram2112_right := by decide +kernel

private def box27686_28_gram2113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2112_left.bind (run row27686Orientation.signs 14 0xa051984084a787a380a3a073a3414031507375a1a471637143717031))).map Grid.toRows)
private def box27686_28_gram2113_run0 : Option (Grid 12) := box27686_28_gram2113_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2113_run0_eq : (box27686_28_gram2112_left.bind (run row27686Orientation.signs 14 0xa051984084a787a380a3a073a3414031507375a1a471637143717031)) = box27686_28_gram2113_run0 := by decide +kernel

private theorem box27686_28_gram2113_run : box27686_28_gram2112_left.bind (run row27686Orientation.signs 14 0xa051984084a787a380a3a073a3414031507375a1a471637143717031) = box27686_28_gram2113_run0 :=
  box27686_28_gram2113_run0_eq

private def box27686_28_gram2113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2113_run0 0 0 3 7 (50360198565897) false).map Grid.toRows)
private def box27686_28_gram2113_left : Option (Grid 12) := box27686_28_gram2113_leftRows.map Grid.ofRows
private theorem box27686_28_gram2113_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2113_run0 0 0 3 7 (50360198565897) false = box27686_28_gram2113_left := by decide +kernel

private def box27686_28_gram2113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2113_run0 0 0 3 7 (50360198565897) true).map Grid.toRows)
private def box27686_28_gram2113_right : Option (Grid 12) := box27686_28_gram2113_rightRows.map Grid.ofRows
private theorem box27686_28_gram2113_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2113_run0 0 0 3 7 (50360198565897) true = box27686_28_gram2113_right := by decide +kernel

private def box27686_28_gram2114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2113_left.bind (run row27686Orientation.signs 11 0x6372403132a03270a9402173a0735371437170313270))).map Grid.toRows)
private def box27686_28_gram2114_run0 : Option (Grid 12) := box27686_28_gram2114_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2114_run0_eq : (box27686_28_gram2113_left.bind (run row27686Orientation.signs 11 0x6372403132a03270a9402173a0735371437170313270)) = box27686_28_gram2114_run0 := by decide +kernel

private theorem box27686_28_gram2114_run : box27686_28_gram2113_left.bind (run row27686Orientation.signs 11 0x6372403132a03270a9402173a0735371437170313270) = box27686_28_gram2114_run0 :=
  box27686_28_gram2114_run0_eq

private def box27686_28_gram2114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2114_run0 0 0 1 10 (147143773887987) false).map Grid.toRows)
private def box27686_28_gram2114_left : Option (Grid 12) := box27686_28_gram2114_leftRows.map Grid.ofRows
private theorem box27686_28_gram2114_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2114_run0 0 0 1 10 (147143773887987) false = box27686_28_gram2114_left := by decide +kernel

private def box27686_28_gram2114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2114_run0 0 0 1 10 (147143773887987) true).map Grid.toRows)
private def box27686_28_gram2114_right : Option (Grid 12) := box27686_28_gram2114_rightRows.map Grid.ofRows
private theorem box27686_28_gram2114_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2114_run0 0 0 1 10 (147143773887987) true = box27686_28_gram2114_right := by decide +kernel

private def box27686_28_gram2115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2114_left.bind (run row27686Orientation.signs 32 0x93a898b698a396a3a9836352a341a6218621a94086b943a761a598a396a382a390a38193a9839873a27382735273a653914363525371a34132a0a9409740914043a7a67587a390a3a9835273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_28_gram2115_run0 : Option (Grid 12) := box27686_28_gram2115_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2115_run0_eq : (box27686_28_gram2114_left.bind (run row27686Orientation.signs 32 0x93a898b698a396a3a9836352a341a6218621a94086b943a761a598a396a382a390a38193a9839873a27382735273a653914363525371a34132a0a9409740914043a7a67587a390a3a9835273a07375a1a471a051a341)) = box27686_28_gram2115_run0 := by decide +kernel

private def box27686_28_gram2115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2115_run0.bind (run row27686Orientation.signs 11 0x93a898b698a396a3a9836352a341a6218621a94086b9))).map Grid.toRows)
private def box27686_28_gram2115_run32 : Option (Grid 12) := box27686_28_gram2115_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2115_run32_eq : (box27686_28_gram2115_run0.bind (run row27686Orientation.signs 11 0x93a898b698a396a3a9836352a341a6218621a94086b9)) = box27686_28_gram2115_run32 := by decide +kernel

private theorem box27686_28_gram2115_run : box27686_28_gram2114_left.bind (run row27686Orientation.signs 43 0x93a898b698a396a3a9836352a341a6218621a94086b943a761a598a396a382a390a38193a9839873a27382735273a653914363525371a34132a0a9409740914043a7a67587a390a3a9835273a07375a1a471a051a341) = box27686_28_gram2115_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x93a898b698a396a3a9836352a341a6218621a94086b943a761a598a396a382a390a38193a9839873a27382735273a653914363525371a34132a0a9409740914043a7a67587a390a3a9835273a07375a1a471a051a341 box27686_28_gram2115_run0_eq (box27686_28_gram2115_run32_eq)

def box27686_28_gram2115 : Tree 12 := .close 43 0x93a898b698a396a3a9836352a341a6218621a94086b943a761a598a396a382a390a38193a9839873a27382735273a653914363525371a34132a0a9409740914043a7a67587a390a3a9835273a07375a1a471a051a341
private theorem box27686_28_gram2115_checked : box27686_28_gram2115.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2114_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2115_run (by decide +kernel)

private def box27686_28_gram2116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2114_right.bind (run row27686Orientation.signs 32 0x7632769197613261762132a09140762063a960a996b861a597a396a3a9839873a273217391436352a3414031a621862132a021a0a940974086b943a761a587a396a390a38193a9839873a27382735273a073a653914363525371a341403132a0a9409740914043a7a67587a390a3a983a2735273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_28_gram2116_run0 : Option (Grid 12) := box27686_28_gram2116_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2116_run0_eq : (box27686_28_gram2114_right.bind (run row27686Orientation.signs 32 0x7632769197613261762132a09140762063a960a996b861a597a396a3a9839873a273217391436352a3414031a621862132a021a0a940974086b943a761a587a396a390a38193a9839873a27382735273a073a653914363525371a341403132a0a9409740914043a7a67587a390a3a983a2735273a07375a1a471a051a341)) = box27686_28_gram2116_run0 := by decide +kernel

private def box27686_28_gram2116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2116_run0.bind (run row27686Orientation.signs 31 0x7632769197613261762132a09140762063a960a996b861a597a396a3a9839873a273217391436352a3414031a621862132a021a0a940974086b943a761a5))).map Grid.toRows)
private def box27686_28_gram2116_run32 : Option (Grid 12) := box27686_28_gram2116_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2116_run32_eq : (box27686_28_gram2116_run0.bind (run row27686Orientation.signs 31 0x7632769197613261762132a09140762063a960a996b861a597a396a3a9839873a273217391436352a3414031a621862132a021a0a940974086b943a761a5)) = box27686_28_gram2116_run32 := by decide +kernel

private theorem box27686_28_gram2116_run : box27686_28_gram2114_right.bind (run row27686Orientation.signs 63 0x7632769197613261762132a09140762063a960a996b861a597a396a3a9839873a273217391436352a3414031a621862132a021a0a940974086b943a761a587a396a390a38193a9839873a27382735273a073a653914363525371a341403132a0a9409740914043a7a67587a390a3a983a2735273a07375a1a471a051a341) = box27686_28_gram2116_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x7632769197613261762132a09140762063a960a996b861a597a396a3a9839873a273217391436352a3414031a621862132a021a0a940974086b943a761a587a396a390a38193a9839873a27382735273a073a653914363525371a341403132a0a9409740914043a7a67587a390a3a983a2735273a07375a1a471a051a341 box27686_28_gram2116_run0_eq (box27686_28_gram2116_run32_eq)

def box27686_28_gram2116 : Tree 12 := .close 63 0x7632769197613261762132a09140762063a960a996b861a597a396a3a9839873a273217391436352a3414031a621862132a021a0a940974086b943a761a587a396a390a38193a9839873a27382735273a073a653914363525371a341403132a0a9409740914043a7a67587a390a3a983a2735273a07375a1a471a051a341
private theorem box27686_28_gram2116_checked : box27686_28_gram2116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2114_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2116_run (by decide +kernel)

def box27686_28_gram2114 : Tree 12 := .split 11 0x6372403132a03270a9402173a0735371437170313270 1 10 (147143773887987) box27686_28_gram2115 box27686_28_gram2116
private theorem box27686_28_gram2114_checked : box27686_28_gram2114.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2113_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2114_run box27686_28_gram2114_left_eq box27686_28_gram2114_right_eq box27686_28_gram2115_checked box27686_28_gram2116_checked

private def box27686_28_gram2117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2113_right.bind (run row27686Orientation.signs 10 0x637240313270a940217363715371437132717031))).map Grid.toRows)
private def box27686_28_gram2117_run0 : Option (Grid 12) := box27686_28_gram2117_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2117_run0_eq : (box27686_28_gram2113_right.bind (run row27686Orientation.signs 10 0x637240313270a940217363715371437132717031)) = box27686_28_gram2117_run0 := by decide +kernel

private theorem box27686_28_gram2117_run : box27686_28_gram2113_right.bind (run row27686Orientation.signs 10 0x637240313270a940217363715371437132717031) = box27686_28_gram2117_run0 :=
  box27686_28_gram2117_run0_eq

private def box27686_28_gram2117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2117_run0 0 0 1 10 (147143773887987) false).map Grid.toRows)
private def box27686_28_gram2117_left : Option (Grid 12) := box27686_28_gram2117_leftRows.map Grid.ofRows
private theorem box27686_28_gram2117_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2117_run0 0 0 1 10 (147143773887987) false = box27686_28_gram2117_left := by decide +kernel

private def box27686_28_gram2117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2117_run0 0 0 1 10 (147143773887987) true).map Grid.toRows)
private def box27686_28_gram2117_right : Option (Grid 12) := box27686_28_gram2117_rightRows.map Grid.ofRows
private theorem box27686_28_gram2117_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2117_run0 0 0 1 10 (147143773887987) true = box27686_28_gram2117_right := by decide +kernel

private def box27686_28_gram2118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2117_left.bind (run row27686Orientation.signs 32 0x93a898b698a396a3a9836352a341a621862132a021a0a94086b943a761a598a396a382a390a38193a9839873a27382735273a073a653914363525371a34132a0a9409740914043a7a67587a390a3a9835273a07375a182a1a471a051a341))).map Grid.toRows)
private def box27686_28_gram2118_run0 : Option (Grid 12) := box27686_28_gram2118_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2118_run0_eq : (box27686_28_gram2117_left.bind (run row27686Orientation.signs 32 0x93a898b698a396a3a9836352a341a621862132a021a0a94086b943a761a598a396a382a390a38193a9839873a27382735273a073a653914363525371a34132a0a9409740914043a7a67587a390a3a9835273a07375a182a1a471a051a341)) = box27686_28_gram2118_run0 := by decide +kernel

private def box27686_28_gram2118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2118_run0.bind (run row27686Orientation.signs 15 0x93a898b698a396a3a9836352a341a621862132a021a0a94086b943a761a5))).map Grid.toRows)
private def box27686_28_gram2118_run32 : Option (Grid 12) := box27686_28_gram2118_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2118_run32_eq : (box27686_28_gram2118_run0.bind (run row27686Orientation.signs 15 0x93a898b698a396a3a9836352a341a621862132a021a0a94086b943a761a5)) = box27686_28_gram2118_run32 := by decide +kernel

private theorem box27686_28_gram2118_run : box27686_28_gram2117_left.bind (run row27686Orientation.signs 47 0x93a898b698a396a3a9836352a341a621862132a021a0a94086b943a761a598a396a382a390a38193a9839873a27382735273a073a653914363525371a34132a0a9409740914043a7a67587a390a3a9835273a07375a182a1a471a051a341) = box27686_28_gram2118_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x93a898b698a396a3a9836352a341a621862132a021a0a94086b943a761a598a396a382a390a38193a9839873a27382735273a073a653914363525371a34132a0a9409740914043a7a67587a390a3a9835273a07375a182a1a471a051a341 box27686_28_gram2118_run0_eq (box27686_28_gram2118_run32_eq)

def box27686_28_gram2118 : Tree 12 := .close 47 0x93a898b698a396a3a9836352a341a621862132a021a0a94086b943a761a598a396a382a390a38193a9839873a27382735273a073a653914363525371a34132a0a9409740914043a7a67587a390a3a9835273a07375a182a1a471a051a341
private theorem box27686_28_gram2118_checked : box27686_28_gram2118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2117_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2118_run (by decide +kernel)

private def box27686_28_gram2119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2117_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a596759873957382739571a6218621762132a021a09740914086b961a587a396a390a38193a9839873a2738273a073a6537653914363525371a341403132a0a940974043a7a67587a390a3a2735273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_28_gram2119_run0 : Option (Grid 12) := box27686_28_gram2119_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2119_run0_eq : (box27686_28_gram2117_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a596759873957382739571a6218621762132a021a09740914086b961a587a396a390a38193a9839873a2738273a073a6537653914363525371a341403132a0a940974043a7a67587a390a3a2735273a07375a1a471a051a341)) = box27686_28_gram2119_run0 := by decide +kernel

private def box27686_28_gram2119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2119_run0.bind (run row27686Orientation.signs 17 0x862186b996b898b661a596759873957382739571a6218621762132a021a097409140))).map Grid.toRows)
private def box27686_28_gram2119_run32 : Option (Grid 12) := box27686_28_gram2119_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2119_run32_eq : (box27686_28_gram2119_run0.bind (run row27686Orientation.signs 17 0x862186b996b898b661a596759873957382739571a6218621762132a021a097409140)) = box27686_28_gram2119_run32 := by decide +kernel

private theorem box27686_28_gram2119_run : box27686_28_gram2117_right.bind (run row27686Orientation.signs 49 0x862186b996b898b661a596759873957382739571a6218621762132a021a09740914086b961a587a396a390a38193a9839873a2738273a073a6537653914363525371a341403132a0a940974043a7a67587a390a3a2735273a07375a1a471a051a341) = box27686_28_gram2119_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x862186b996b898b661a596759873957382739571a6218621762132a021a09740914086b961a587a396a390a38193a9839873a2738273a073a6537653914363525371a341403132a0a940974043a7a67587a390a3a2735273a07375a1a471a051a341 box27686_28_gram2119_run0_eq (box27686_28_gram2119_run32_eq)

def box27686_28_gram2119 : Tree 12 := .close 49 0x862186b996b898b661a596759873957382739571a6218621762132a021a09740914086b961a587a396a390a38193a9839873a2738273a073a6537653914363525371a341403132a0a940974043a7a67587a390a3a2735273a07375a1a471a051a341
private theorem box27686_28_gram2119_checked : box27686_28_gram2119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2117_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2119_run (by decide +kernel)

def box27686_28_gram2117 : Tree 12 := .split 10 0x637240313270a940217363715371437132717031 1 10 (147143773887987) box27686_28_gram2118 box27686_28_gram2119
private theorem box27686_28_gram2117_checked : box27686_28_gram2117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2113_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2117_run box27686_28_gram2117_left_eq box27686_28_gram2117_right_eq box27686_28_gram2118_checked box27686_28_gram2119_checked

def box27686_28_gram2113 : Tree 12 := .split 14 0xa051984084a787a380a3a073a3414031507375a1a471637143717031 3 7 (50360198565897) box27686_28_gram2114 box27686_28_gram2117
private theorem box27686_28_gram2113_checked : box27686_28_gram2113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2112_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2113_run box27686_28_gram2113_left_eq box27686_28_gram2113_right_eq box27686_28_gram2114_checked box27686_28_gram2117_checked

private def box27686_28_gram2120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2112_right.bind (run row27686Orientation.signs 7 0xa34143a787a375a1a471a3717031))).map Grid.toRows)
private def box27686_28_gram2120_run0 : Option (Grid 12) := box27686_28_gram2120_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2120_run0_eq : (box27686_28_gram2112_right.bind (run row27686Orientation.signs 7 0xa34143a787a375a1a471a3717031)) = box27686_28_gram2120_run0 := by decide +kernel

private theorem box27686_28_gram2120_run : box27686_28_gram2112_right.bind (run row27686Orientation.signs 7 0xa34143a787a375a1a471a3717031) = box27686_28_gram2120_run0 :=
  box27686_28_gram2120_run0_eq

private def box27686_28_gram2120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2120_run0 0 0 3 7 (50360198565897) false).map Grid.toRows)
private def box27686_28_gram2120_left : Option (Grid 12) := box27686_28_gram2120_leftRows.map Grid.ofRows
private theorem box27686_28_gram2120_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2120_run0 0 0 3 7 (50360198565897) false = box27686_28_gram2120_left := by decide +kernel

private def box27686_28_gram2120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2120_run0 0 0 3 7 (50360198565897) true).map Grid.toRows)
private def box27686_28_gram2120_right : Option (Grid 12) := box27686_28_gram2120_rightRows.map Grid.ofRows
private theorem box27686_28_gram2120_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2120_run0 0 0 3 7 (50360198565897) true = box27686_28_gram2120_right := by decide +kernel

private def box27686_28_gram2121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2120_left.bind (run row27686Orientation.signs 32 0x9761762196b898b661a59671a6218621762186b996b898b661a598739671a6218621762186b961a587a381939873a27382739671a341a62176219740914061a5914390434031a62161a587a3a62143a761a5a273a65376536352a341984084a743a787a3849352732173807390436372a34140313270984084a743a787a3807353717031))).map Grid.toRows)
private def box27686_28_gram2121_run0 : Option (Grid 12) := box27686_28_gram2121_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2121_run0_eq : (box27686_28_gram2120_left.bind (run row27686Orientation.signs 32 0x9761762196b898b661a59671a6218621762186b996b898b661a598739671a6218621762186b961a587a381939873a27382739671a341a62176219740914061a5914390434031a62161a587a3a62143a761a5a273a65376536352a341984084a743a787a3849352732173807390436372a34140313270984084a743a787a3807353717031)) = box27686_28_gram2121_run0 := by decide +kernel

private def box27686_28_gram2121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2121_run0.bind (run row27686Orientation.signs 32 0x9761762196b898b661a59671a6218621762186b996b898b661a598739671a6218621762186b961a587a381939873a27382739671a341a62176219740914061a591439043))).map Grid.toRows)
private def box27686_28_gram2121_run32 : Option (Grid 12) := box27686_28_gram2121_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2121_run32_eq : (box27686_28_gram2121_run0.bind (run row27686Orientation.signs 32 0x9761762196b898b661a59671a6218621762186b996b898b661a598739671a6218621762186b961a587a381939873a27382739671a341a62176219740914061a591439043)) = box27686_28_gram2121_run32 := by decide +kernel

private def box27686_28_gram2121_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2121_run32.bind (run row27686Orientation.signs 2 0x97617621))).map Grid.toRows)
private def box27686_28_gram2121_run64 : Option (Grid 12) := box27686_28_gram2121_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2121_run64_eq : (box27686_28_gram2121_run32.bind (run row27686Orientation.signs 2 0x97617621)) = box27686_28_gram2121_run64 := by decide +kernel

private theorem box27686_28_gram2121_run : box27686_28_gram2120_left.bind (run row27686Orientation.signs 66 0x9761762196b898b661a59671a6218621762186b996b898b661a598739671a6218621762186b961a587a381939873a27382739671a341a62176219740914061a5914390434031a62161a587a3a62143a761a5a273a65376536352a341984084a743a787a3849352732173807390436372a34140313270984084a743a787a3807353717031) = box27686_28_gram2121_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x9761762196b898b661a59671a6218621762186b996b898b661a598739671a6218621762186b961a587a381939873a27382739671a341a62176219740914061a5914390434031a62161a587a3a62143a761a5a273a65376536352a341984084a743a787a3849352732173807390436372a34140313270984084a743a787a3807353717031 box27686_28_gram2121_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x9761762196b898b661a59671a6218621762186b996b898b661a598739671a6218621762186b961a587a381939873a27382739671a341a62176219740914061a591439043 box27686_28_gram2121_run32_eq (box27686_28_gram2121_run64_eq))

def box27686_28_gram2121 : Tree 12 := .close 66 0x9761762196b898b661a59671a6218621762186b996b898b661a598739671a6218621762186b961a587a381939873a27382739671a341a62176219740914061a5914390434031a62161a587a3a62143a761a5a273a65376536352a341984084a743a787a3849352732173807390436372a34140313270984084a743a787a3807353717031
private theorem box27686_28_gram2121_checked : box27686_28_gram2121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2120_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2121_run (by decide +kernel)

private def box27686_28_gram2122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2120_right.bind (run row27686Orientation.signs 32 0x869186b996b898b696718621762186b996b898b661a59671a6218621762186b961a581939873827391439671a62176219740914061a587a3a3414031a62161a5a62143a761a5a273a6537653914390436352a3414031984084a743a787a38493527321739043a34140313270984084a743a787a380736372537170313270))).map Grid.toRows)
private def box27686_28_gram2122_run0 : Option (Grid 12) := box27686_28_gram2122_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2122_run0_eq : (box27686_28_gram2120_right.bind (run row27686Orientation.signs 32 0x869186b996b898b696718621762186b996b898b661a59671a6218621762186b961a581939873827391439671a62176219740914061a587a3a3414031a62161a5a62143a761a5a273a6537653914390436352a3414031984084a743a787a38493527321739043a34140313270984084a743a787a380736372537170313270)) = box27686_28_gram2122_run0 := by decide +kernel

private def box27686_28_gram2122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2122_run0.bind (run row27686Orientation.signs 31 0x869186b996b898b696718621762186b996b898b661a59671a6218621762186b961a581939873827391439671a62176219740914061a587a3a3414031a621))).map Grid.toRows)
private def box27686_28_gram2122_run32 : Option (Grid 12) := box27686_28_gram2122_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2122_run32_eq : (box27686_28_gram2122_run0.bind (run row27686Orientation.signs 31 0x869186b996b898b696718621762186b996b898b661a59671a6218621762186b961a581939873827391439671a62176219740914061a587a3a3414031a621)) = box27686_28_gram2122_run32 := by decide +kernel

private theorem box27686_28_gram2122_run : box27686_28_gram2120_right.bind (run row27686Orientation.signs 63 0x869186b996b898b696718621762186b996b898b661a59671a6218621762186b961a581939873827391439671a62176219740914061a587a3a3414031a62161a5a62143a761a5a273a6537653914390436352a3414031984084a743a787a38493527321739043a34140313270984084a743a787a380736372537170313270) = box27686_28_gram2122_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x869186b996b898b696718621762186b996b898b661a59671a6218621762186b961a581939873827391439671a62176219740914061a587a3a3414031a62161a5a62143a761a5a273a6537653914390436352a3414031984084a743a787a38493527321739043a34140313270984084a743a787a380736372537170313270 box27686_28_gram2122_run0_eq (box27686_28_gram2122_run32_eq)

def box27686_28_gram2122 : Tree 12 := .close 63 0x869186b996b898b696718621762186b996b898b661a59671a6218621762186b961a581939873827391439671a62176219740914061a587a3a3414031a62161a5a62143a761a5a273a6537653914390436352a3414031984084a743a787a38493527321739043a34140313270984084a743a787a380736372537170313270
private theorem box27686_28_gram2122_checked : box27686_28_gram2122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2120_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2122_run (by decide +kernel)

def box27686_28_gram2120 : Tree 12 := .split 7 0xa34143a787a375a1a471a3717031 3 7 (50360198565897) box27686_28_gram2121 box27686_28_gram2122
private theorem box27686_28_gram2120_checked : box27686_28_gram2120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2112_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2120_run box27686_28_gram2120_left_eq box27686_28_gram2120_right_eq box27686_28_gram2121_checked box27686_28_gram2122_checked

def box27686_28_gram2112 : Tree 12 := .split 0 0x0 1 7 (-84321838097613) box27686_28_gram2113 box27686_28_gram2120
private theorem box27686_28_gram2112_checked : box27686_28_gram2112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2111_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2112_run box27686_28_gram2112_left_eq box27686_28_gram2112_right_eq box27686_28_gram2113_checked box27686_28_gram2120_checked

private def box27686_28_gram2123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2111_right.bind (run row27686Orientation.signs 8 0x403143a787a3a34143a787a1a471a341))).map Grid.toRows)
private def box27686_28_gram2123_run0 : Option (Grid 12) := box27686_28_gram2123_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2123_run0_eq : (box27686_28_gram2111_right.bind (run row27686Orientation.signs 8 0x403143a787a3a34143a787a1a471a341)) = box27686_28_gram2123_run0 := by decide +kernel

private theorem box27686_28_gram2123_run : box27686_28_gram2111_right.bind (run row27686Orientation.signs 8 0x403143a787a3a34143a787a1a471a341) = box27686_28_gram2123_run0 :=
  box27686_28_gram2123_run0_eq

private def box27686_28_gram2123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2123_run0 0 0 1 7 (-84321838097613) false).map Grid.toRows)
private def box27686_28_gram2123_left : Option (Grid 12) := box27686_28_gram2123_leftRows.map Grid.ofRows
private theorem box27686_28_gram2123_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2123_run0 0 0 1 7 (-84321838097613) false = box27686_28_gram2123_left := by decide +kernel

private def box27686_28_gram2123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2123_run0 0 0 1 7 (-84321838097613) true).map Grid.toRows)
private def box27686_28_gram2123_right : Option (Grid 12) := box27686_28_gram2123_rightRows.map Grid.ofRows
private theorem box27686_28_gram2123_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2123_run0 0 0 1 7 (-84321838097613) true = box27686_28_gram2123_right := by decide +kernel

private def box27686_28_gram2124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2123_left.bind (run row27686Orientation.signs 22 0xa34143a7a27332a0a273a051a341503143a75371a3413270984084a7a6758073507375a1a471637143717031))).map Grid.toRows)
private def box27686_28_gram2124_run0 : Option (Grid 12) := box27686_28_gram2124_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2124_run0_eq : (box27686_28_gram2123_left.bind (run row27686Orientation.signs 22 0xa34143a7a27332a0a273a051a341503143a75371a3413270984084a7a6758073507375a1a471637143717031)) = box27686_28_gram2124_run0 := by decide +kernel

private theorem box27686_28_gram2124_run : box27686_28_gram2123_left.bind (run row27686Orientation.signs 22 0xa34143a7a27332a0a273a051a341503143a75371a3413270984084a7a6758073507375a1a471637143717031) = box27686_28_gram2124_run0 :=
  box27686_28_gram2124_run0_eq

private def box27686_28_gram2124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2124_run0 0 0 3 7 (50360198565897) false).map Grid.toRows)
private def box27686_28_gram2124_left : Option (Grid 12) := box27686_28_gram2124_leftRows.map Grid.ofRows
private theorem box27686_28_gram2124_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2124_run0 0 0 3 7 (50360198565897) false = box27686_28_gram2124_left := by decide +kernel

private def box27686_28_gram2124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2124_run0 0 0 3 7 (50360198565897) true).map Grid.toRows)
private def box27686_28_gram2124_right : Option (Grid 12) := box27686_28_gram2124_rightRows.map Grid.ofRows
private theorem box27686_28_gram2124_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2124_run0 0 0 3 7 (50360198565897) true = box27686_28_gram2124_right := by decide +kernel

private def box27686_28_gram2125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2124_left.bind (run row27686Orientation.signs 32 0x63b8b39898b69873967186217621632186b996b861a581939671a621862176219740914086b961a596a390a381939873a2738273914376926352a3414031a62132a0a9409740914043a761a587a396a392a390a3a2735273a073a6536352a341403132a0a94043a752732173a07390436372a3414031327043717031))).map Grid.toRows)
private def box27686_28_gram2125_run0 : Option (Grid 12) := box27686_28_gram2125_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2125_run0_eq : (box27686_28_gram2124_left.bind (run row27686Orientation.signs 32 0x63b8b39898b69873967186217621632186b996b861a581939671a621862176219740914086b961a596a390a381939873a2738273914376926352a3414031a62132a0a9409740914043a761a587a396a392a390a3a2735273a073a6536352a341403132a0a94043a752732173a07390436372a3414031327043717031)) = box27686_28_gram2125_run0 := by decide +kernel

private def box27686_28_gram2125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2125_run0.bind (run row27686Orientation.signs 30 0x63b8b39898b69873967186217621632186b996b861a581939671a621862176219740914086b961a596a390a381939873a2738273914376926352a341))).map Grid.toRows)
private def box27686_28_gram2125_run32 : Option (Grid 12) := box27686_28_gram2125_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2125_run32_eq : (box27686_28_gram2125_run0.bind (run row27686Orientation.signs 30 0x63b8b39898b69873967186217621632186b996b861a581939671a621862176219740914086b961a596a390a381939873a2738273914376926352a341)) = box27686_28_gram2125_run32 := by decide +kernel

private theorem box27686_28_gram2125_run : box27686_28_gram2124_left.bind (run row27686Orientation.signs 62 0x63b8b39898b69873967186217621632186b996b861a581939671a621862176219740914086b961a596a390a381939873a2738273914376926352a3414031a62132a0a9409740914043a761a587a396a392a390a3a2735273a073a6536352a341403132a0a94043a752732173a07390436372a3414031327043717031) = box27686_28_gram2125_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x63b8b39898b69873967186217621632186b996b861a581939671a621862176219740914086b961a596a390a381939873a2738273914376926352a3414031a62132a0a9409740914043a761a587a396a392a390a3a2735273a073a6536352a341403132a0a94043a752732173a07390436372a3414031327043717031 box27686_28_gram2125_run0_eq (box27686_28_gram2125_run32_eq)

def box27686_28_gram2125 : Tree 12 := .close 62 0x63b8b39898b69873967186217621632186b996b861a581939671a621862176219740914086b961a596a390a381939873a2738273914376926352a3414031a62132a0a9409740914043a761a587a396a392a390a3a2735273a073a6536352a341403132a0a94043a752732173a07390436372a3414031327043717031
private theorem box27686_28_gram2125_checked : box27686_28_gram2125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2124_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2125_run (by decide +kernel)

private def box27686_28_gram2126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2124_right.bind (run row27686Orientation.signs 32 0x96b898b698739671862176219740914086b961a587a390a3819398738273217391439671a341a621762132a0a940974061a587a34031a62143a761a5a2732173a073a6537653914390436352a341403132a043a7a2735273a0736372637153713271703132a0))).map Grid.toRows)
private def box27686_28_gram2126_run0 : Option (Grid 12) := box27686_28_gram2126_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2126_run0_eq : (box27686_28_gram2124_right.bind (run row27686Orientation.signs 32 0x96b898b698739671862176219740914086b961a587a390a3819398738273217391439671a341a621762132a0a940974061a587a34031a62143a761a5a2732173a073a6537653914390436352a341403132a043a7a2735273a0736372637153713271703132a0)) = box27686_28_gram2126_run0 := by decide +kernel

private def box27686_28_gram2126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2126_run0.bind (run row27686Orientation.signs 19 0x96b898b698739671862176219740914086b961a587a390a3819398738273217391439671a341))).map Grid.toRows)
private def box27686_28_gram2126_run32 : Option (Grid 12) := box27686_28_gram2126_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2126_run32_eq : (box27686_28_gram2126_run0.bind (run row27686Orientation.signs 19 0x96b898b698739671862176219740914086b961a587a390a3819398738273217391439671a341)) = box27686_28_gram2126_run32 := by decide +kernel

private theorem box27686_28_gram2126_run : box27686_28_gram2124_right.bind (run row27686Orientation.signs 51 0x96b898b698739671862176219740914086b961a587a390a3819398738273217391439671a341a621762132a0a940974061a587a34031a62143a761a5a2732173a073a6537653914390436352a341403132a043a7a2735273a0736372637153713271703132a0) = box27686_28_gram2126_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x96b898b698739671862176219740914086b961a587a390a3819398738273217391439671a341a621762132a0a940974061a587a34031a62143a761a5a2732173a073a6537653914390436352a341403132a043a7a2735273a0736372637153713271703132a0 box27686_28_gram2126_run0_eq (box27686_28_gram2126_run32_eq)

def box27686_28_gram2126 : Tree 12 := .close 51 0x96b898b698739671862176219740914086b961a587a390a3819398738273217391439671a341a621762132a0a940974061a587a34031a62143a761a5a2732173a073a6537653914390436352a341403132a043a7a2735273a0736372637153713271703132a0
private theorem box27686_28_gram2126_checked : box27686_28_gram2126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2124_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2126_run (by decide +kernel)

def box27686_28_gram2124 : Tree 12 := .split 22 0xa34143a7a27332a0a273a051a341503143a75371a3413270984084a7a6758073507375a1a471637143717031 3 7 (50360198565897) box27686_28_gram2125 box27686_28_gram2126
private theorem box27686_28_gram2124_checked : box27686_28_gram2124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2123_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2124_run box27686_28_gram2124_left_eq box27686_28_gram2124_right_eq box27686_28_gram2125_checked box27686_28_gram2126_checked

private def box27686_28_gram2127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2123_right.bind (run row27686Orientation.signs 18 0xa34143a7a341984084a743a787a380a3a051a341a675507387a175a1a471637143717031))).map Grid.toRows)
private def box27686_28_gram2127_run0 : Option (Grid 12) := box27686_28_gram2127_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2127_run0_eq : (box27686_28_gram2123_right.bind (run row27686Orientation.signs 18 0xa34143a7a341984084a743a787a380a3a051a341a675507387a175a1a471637143717031)) = box27686_28_gram2127_run0 := by decide +kernel

private theorem box27686_28_gram2127_run : box27686_28_gram2123_right.bind (run row27686Orientation.signs 18 0xa34143a7a341984084a743a787a380a3a051a341a675507387a175a1a471637143717031) = box27686_28_gram2127_run0 :=
  box27686_28_gram2127_run0_eq

private def box27686_28_gram2127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2127_run0 0 0 3 7 (50360198565897) false).map Grid.toRows)
private def box27686_28_gram2127_left : Option (Grid 12) := box27686_28_gram2127_leftRows.map Grid.ofRows
private theorem box27686_28_gram2127_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2127_run0 0 0 3 7 (50360198565897) false = box27686_28_gram2127_left := by decide +kernel

private def box27686_28_gram2127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2127_run0 0 0 3 7 (50360198565897) true).map Grid.toRows)
private def box27686_28_gram2127_right : Option (Grid 12) := box27686_28_gram2127_rightRows.map Grid.ofRows
private theorem box27686_28_gram2127_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2127_run0 0 0 3 7 (50360198565897) true = box27686_28_gram2127_right := by decide +kernel

private def box27686_28_gram2128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2127_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6967186217621632186b996b898b661a598739671a621862176219740914086b996a561a587a396a381939873a27382739143904376929571a3414031a62192a032a0a9409740914043a761a587a3a2732173a073a653914390436352a3414031327043a752736372537170313270))).map Grid.toRows)
private def box27686_28_gram2128_run0 : Option (Grid 12) := box27686_28_gram2128_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2128_run0_eq : (box27686_28_gram2127_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6967186217621632186b996b898b661a598739671a621862176219740914086b996a561a587a396a381939873a27382739143904376929571a3414031a62192a032a0a9409740914043a761a587a3a2732173a073a653914390436352a3414031327043a752736372537170313270)) = box27686_28_gram2128_run0 := by decide +kernel

private def box27686_28_gram2128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2128_run0.bind (run row27686Orientation.signs 26 0x63b8b39898b6967186217621632186b996b898b661a598739671a621862176219740914086b996a561a587a396a381939873a273))).map Grid.toRows)
private def box27686_28_gram2128_run32 : Option (Grid 12) := box27686_28_gram2128_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2128_run32_eq : (box27686_28_gram2128_run0.bind (run row27686Orientation.signs 26 0x63b8b39898b6967186217621632186b996b898b661a598739671a621862176219740914086b996a561a587a396a381939873a273)) = box27686_28_gram2128_run32 := by decide +kernel

private theorem box27686_28_gram2128_run : box27686_28_gram2127_left.bind (run row27686Orientation.signs 58 0x63b8b39898b6967186217621632186b996b898b661a598739671a621862176219740914086b996a561a587a396a381939873a27382739143904376929571a3414031a62192a032a0a9409740914043a761a587a3a2732173a073a653914390436352a3414031327043a752736372537170313270) = box27686_28_gram2128_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x63b8b39898b6967186217621632186b996b898b661a598739671a621862176219740914086b996a561a587a396a381939873a27382739143904376929571a3414031a62192a032a0a9409740914043a761a587a3a2732173a073a653914390436352a3414031327043a752736372537170313270 box27686_28_gram2128_run0_eq (box27686_28_gram2128_run32_eq)

def box27686_28_gram2128 : Tree 12 := .close 58 0x63b8b39898b6967186217621632186b996b898b661a598739671a621862176219740914086b996a561a587a396a381939873a27382739143904376929571a3414031a62192a032a0a9409740914043a761a587a3a2732173a073a653914390436352a3414031327043a752736372537170313270
private theorem box27686_28_gram2128_checked : box27686_28_gram2128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2127_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2128_run (by decide +kernel)

private def box27686_28_gram2129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2127_right.bind (run row27686Orientation.signs 32 0xb3a8ba98b39898b6ba9296718621762186b996b898b6b29661a5819398739671a62186217621a940974086b996a561a587a396a392a381939873a27382739143904376929571a3414031a62192a0a940974043a761a587a3a2732173a073a653914390436352a341403132a0327043a75273a0736372537170313270))).map Grid.toRows)
private def box27686_28_gram2129_run0 : Option (Grid 12) := box27686_28_gram2129_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2129_run0_eq : (box27686_28_gram2127_right.bind (run row27686Orientation.signs 32 0xb3a8ba98b39898b6ba9296718621762186b996b898b6b29661a5819398739671a62186217621a940974086b996a561a587a396a392a381939873a27382739143904376929571a3414031a62192a0a940974043a761a587a3a2732173a073a653914390436352a341403132a0327043a75273a0736372537170313270)) = box27686_28_gram2129_run0 := by decide +kernel

private def box27686_28_gram2129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2129_run0.bind (run row27686Orientation.signs 30 0xb3a8ba98b39898b6ba9296718621762186b996b898b6b29661a5819398739671a62186217621a940974086b996a561a587a396a392a381939873a273))).map Grid.toRows)
private def box27686_28_gram2129_run32 : Option (Grid 12) := box27686_28_gram2129_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2129_run32_eq : (box27686_28_gram2129_run0.bind (run row27686Orientation.signs 30 0xb3a8ba98b39898b6ba9296718621762186b996b898b6b29661a5819398739671a62186217621a940974086b996a561a587a396a392a381939873a273)) = box27686_28_gram2129_run32 := by decide +kernel

private theorem box27686_28_gram2129_run : box27686_28_gram2127_right.bind (run row27686Orientation.signs 62 0xb3a8ba98b39898b6ba9296718621762186b996b898b6b29661a5819398739671a62186217621a940974086b996a561a587a396a392a381939873a27382739143904376929571a3414031a62192a0a940974043a761a587a3a2732173a073a653914390436352a341403132a0327043a75273a0736372537170313270) = box27686_28_gram2129_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0xb3a8ba98b39898b6ba9296718621762186b996b898b6b29661a5819398739671a62186217621a940974086b996a561a587a396a392a381939873a27382739143904376929571a3414031a62192a0a940974043a761a587a3a2732173a073a653914390436352a341403132a0327043a75273a0736372537170313270 box27686_28_gram2129_run0_eq (box27686_28_gram2129_run32_eq)

def box27686_28_gram2129 : Tree 12 := .close 62 0xb3a8ba98b39898b6ba9296718621762186b996b898b6b29661a5819398739671a62186217621a940974086b996a561a587a396a392a381939873a27382739143904376929571a3414031a62192a0a940974043a761a587a3a2732173a073a653914390436352a341403132a0327043a75273a0736372537170313270
private theorem box27686_28_gram2129_checked : box27686_28_gram2129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2127_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2129_run (by decide +kernel)

def box27686_28_gram2127 : Tree 12 := .split 18 0xa34143a7a341984084a743a787a380a3a051a341a675507387a175a1a471637143717031 3 7 (50360198565897) box27686_28_gram2128 box27686_28_gram2129
private theorem box27686_28_gram2127_checked : box27686_28_gram2127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2123_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2127_run box27686_28_gram2127_left_eq box27686_28_gram2127_right_eq box27686_28_gram2128_checked box27686_28_gram2129_checked

def box27686_28_gram2123 : Tree 12 := .split 8 0x403143a787a3a34143a787a1a471a341 1 7 (-84321838097613) box27686_28_gram2124 box27686_28_gram2127
private theorem box27686_28_gram2123_checked : box27686_28_gram2123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2111_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2123_run box27686_28_gram2123_left_eq box27686_28_gram2123_right_eq box27686_28_gram2124_checked box27686_28_gram2127_checked

def box27686_28_gram2111 : Tree 12 := .split 3 0x923032707031 1 10 (152780222060810) box27686_28_gram2112 box27686_28_gram2123
theorem box27686_28_gram2111_checked : box27686_28_gram2111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2110_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2111_run box27686_28_gram2111_left_eq box27686_28_gram2111_right_eq box27686_28_gram2112_checked box27686_28_gram2123_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
