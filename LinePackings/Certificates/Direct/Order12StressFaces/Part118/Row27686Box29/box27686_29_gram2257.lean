module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_29_gram2257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2256_left.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
private def box27686_29_gram2257_run0 : Option (Grid 12) := box27686_29_gram2257_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2257_run0_eq : (box27686_29_gram2256_left.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_29_gram2257_run0 := by decide +kernel

private theorem box27686_29_gram2257_run : box27686_29_gram2256_left.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_29_gram2257_run0 :=
  box27686_29_gram2257_run0_eq

private def box27686_29_gram2257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2257_run0 0 0 1 10 (153078703905422) false).map Grid.toRows)
private def box27686_29_gram2257_left : Option (Grid 12) := box27686_29_gram2257_leftRows.map Grid.ofRows
private theorem box27686_29_gram2257_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2257_run0 0 0 1 10 (153078703905422) false = box27686_29_gram2257_left := by decide +kernel

private def box27686_29_gram2257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2257_run0 0 0 1 10 (153078703905422) true).map Grid.toRows)
private def box27686_29_gram2257_right : Option (Grid 12) := box27686_29_gram2257_rightRows.map Grid.ofRows
private theorem box27686_29_gram2257_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2257_run0 0 0 1 10 (153078703905422) true = box27686_29_gram2257_right := by decide +kernel

private def box27686_29_gram2258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2257_left.bind (run row27686Orientation.signs 5 0x9140403143a7a341a471))).map Grid.toRows)
private def box27686_29_gram2258_run0 : Option (Grid 12) := box27686_29_gram2258_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2258_run0_eq : (box27686_29_gram2257_left.bind (run row27686Orientation.signs 5 0x9140403143a7a341a471)) = box27686_29_gram2258_run0 := by decide +kernel

private theorem box27686_29_gram2258_run : box27686_29_gram2257_left.bind (run row27686Orientation.signs 5 0x9140403143a7a341a471) = box27686_29_gram2258_run0 :=
  box27686_29_gram2258_run0_eq

private def box27686_29_gram2258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2258_run0 0 0 1 7 (-84480856542188) false).map Grid.toRows)
private def box27686_29_gram2258_left : Option (Grid 12) := box27686_29_gram2258_leftRows.map Grid.ofRows
private theorem box27686_29_gram2258_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2258_run0 0 0 1 7 (-84480856542188) false = box27686_29_gram2258_left := by decide +kernel

private def box27686_29_gram2258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2258_run0 0 0 1 7 (-84480856542188) true).map Grid.toRows)
private def box27686_29_gram2258_right : Option (Grid 12) := box27686_29_gram2258_rightRows.map Grid.ofRows
private theorem box27686_29_gram2258_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2258_run0 0 0 1 7 (-84480856542188) true = box27686_29_gram2258_right := by decide +kernel

private def box27686_29_gram2259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2258_left.bind (run row27686Orientation.signs 6 0xa051507375a1a47163719741))).map Grid.toRows)
private def box27686_29_gram2259_run0 : Option (Grid 12) := box27686_29_gram2259_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2259_run0_eq : (box27686_29_gram2258_left.bind (run row27686Orientation.signs 6 0xa051507375a1a47163719741)) = box27686_29_gram2259_run0 := by decide +kernel

private theorem box27686_29_gram2259_run : box27686_29_gram2258_left.bind (run row27686Orientation.signs 6 0xa051507375a1a47163719741) = box27686_29_gram2259_run0 :=
  box27686_29_gram2259_run0_eq

private def box27686_29_gram2259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2259_run0 0 0 3 7 (50748420181868) false).map Grid.toRows)
private def box27686_29_gram2259_left : Option (Grid 12) := box27686_29_gram2259_leftRows.map Grid.ofRows
private theorem box27686_29_gram2259_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2259_run0 0 0 3 7 (50748420181868) false = box27686_29_gram2259_left := by decide +kernel

private def box27686_29_gram2259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2259_run0 0 0 3 7 (50748420181868) true).map Grid.toRows)
private def box27686_29_gram2259_right : Option (Grid 12) := box27686_29_gram2259_rightRows.map Grid.ofRows
private theorem box27686_29_gram2259_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2259_run0 0 0 3 7 (50748420181868) true = box27686_29_gram2259_right := by decide +kernel

private def box27686_29_gram2260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2259_left.bind (run row27686Orientation.signs 13 0xa9409073974032a02173a0736372a34140313270537143717031))).map Grid.toRows)
private def box27686_29_gram2260_run0 : Option (Grid 12) := box27686_29_gram2260_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2260_run0_eq : (box27686_29_gram2259_left.bind (run row27686Orientation.signs 13 0xa9409073974032a02173a0736372a34140313270537143717031)) = box27686_29_gram2260_run0 := by decide +kernel

private theorem box27686_29_gram2260_run : box27686_29_gram2259_left.bind (run row27686Orientation.signs 13 0xa9409073974032a02173a0736372a34140313270537143717031) = box27686_29_gram2260_run0 :=
  box27686_29_gram2260_run0_eq

private def box27686_29_gram2260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2260_run0 0 0 1 10 (147453632121714) false).map Grid.toRows)
private def box27686_29_gram2260_left : Option (Grid 12) := box27686_29_gram2260_leftRows.map Grid.ofRows
private theorem box27686_29_gram2260_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2260_run0 0 0 1 10 (147453632121714) false = box27686_29_gram2260_left := by decide +kernel

private def box27686_29_gram2260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2260_run0 0 0 1 10 (147453632121714) true).map Grid.toRows)
private def box27686_29_gram2260_right : Option (Grid 12) := box27686_29_gram2260_rightRows.map Grid.ofRows
private theorem box27686_29_gram2260_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2260_run0 0 0 1 10 (147453632121714) true = box27686_29_gram2260_right := by decide +kernel

private def box27686_29_gram2261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2260_left.bind (run row27686Orientation.signs 32 0x86b996b898b698a396a3a9836352a341a621862132a0a94086b943a761a598a396a382a390a38193a9839873a27382735273a073a653914363525371a34132a0a9409840914084a743a7a67587a390a380a35273a07375a182a1a471a051a341))).map Grid.toRows)
private def box27686_29_gram2261_run0 : Option (Grid 12) := box27686_29_gram2261_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2261_run0_eq : (box27686_29_gram2260_left.bind (run row27686Orientation.signs 32 0x86b996b898b698a396a3a9836352a341a621862132a0a94086b943a761a598a396a382a390a38193a9839873a27382735273a073a653914363525371a34132a0a9409840914084a743a7a67587a390a380a35273a07375a182a1a471a051a341)) = box27686_29_gram2261_run0 := by decide +kernel

private def box27686_29_gram2261_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2261_run0.bind (run row27686Orientation.signs 16 0x86b996b898b698a396a3a9836352a341a621862132a0a94086b943a761a598a3))).map Grid.toRows)
private def box27686_29_gram2261_run32 : Option (Grid 12) := box27686_29_gram2261_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2261_run32_eq : (box27686_29_gram2261_run0.bind (run row27686Orientation.signs 16 0x86b996b898b698a396a3a9836352a341a621862132a0a94086b943a761a598a3)) = box27686_29_gram2261_run32 := by decide +kernel

private theorem box27686_29_gram2261_run : box27686_29_gram2260_left.bind (run row27686Orientation.signs 48 0x86b996b898b698a396a3a9836352a341a621862132a0a94086b943a761a598a396a382a390a38193a9839873a27382735273a073a653914363525371a34132a0a9409840914084a743a7a67587a390a380a35273a07375a182a1a471a051a341) = box27686_29_gram2261_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x86b996b898b698a396a3a9836352a341a621862132a0a94086b943a761a598a396a382a390a38193a9839873a27382735273a073a653914363525371a34132a0a9409840914084a743a7a67587a390a380a35273a07375a182a1a471a051a341 box27686_29_gram2261_run0_eq (box27686_29_gram2261_run32_eq)

def box27686_29_gram2261 : Tree 12 := .close 48 0x86b996b898b698a396a3a9836352a341a621862132a0a94086b943a761a598a396a382a390a38193a9839873a27382735273a073a653914363525371a34132a0a9409840914084a743a7a67587a390a380a35273a07375a182a1a471a051a341
private theorem box27686_29_gram2261_checked : box27686_29_gram2261.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2260_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2261_run (by decide +kernel)

private def box27686_29_gram2262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2260_right.bind (run row27686Orientation.signs 32 0x98b698739671862176219740914086b961a587a396a390a38193a98398738273217391436352a3414031a62132a0a94098409740914084a743a761a587a35273a0738073a653765363525371a341403143a7a675a273527375a1a471a051a341))).map Grid.toRows)
private def box27686_29_gram2262_run0 : Option (Grid 12) := box27686_29_gram2262_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2262_run0_eq : (box27686_29_gram2260_right.bind (run row27686Orientation.signs 32 0x98b698739671862176219740914086b961a587a396a390a38193a98398738273217391436352a3414031a62132a0a94098409740914084a743a761a587a35273a0738073a653765363525371a341403143a7a675a273527375a1a471a051a341)) = box27686_29_gram2262_run0 := by decide +kernel

private def box27686_29_gram2262_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2262_run0.bind (run row27686Orientation.signs 16 0x98b698739671862176219740914086b961a587a396a390a38193a98398738273))).map Grid.toRows)
private def box27686_29_gram2262_run32 : Option (Grid 12) := box27686_29_gram2262_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2262_run32_eq : (box27686_29_gram2262_run0.bind (run row27686Orientation.signs 16 0x98b698739671862176219740914086b961a587a396a390a38193a98398738273)) = box27686_29_gram2262_run32 := by decide +kernel

private theorem box27686_29_gram2262_run : box27686_29_gram2260_right.bind (run row27686Orientation.signs 48 0x98b698739671862176219740914086b961a587a396a390a38193a98398738273217391436352a3414031a62132a0a94098409740914084a743a761a587a35273a0738073a653765363525371a341403143a7a675a273527375a1a471a051a341) = box27686_29_gram2262_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x98b698739671862176219740914086b961a587a396a390a38193a98398738273217391436352a3414031a62132a0a94098409740914084a743a761a587a35273a0738073a653765363525371a341403143a7a675a273527375a1a471a051a341 box27686_29_gram2262_run0_eq (box27686_29_gram2262_run32_eq)

def box27686_29_gram2262 : Tree 12 := .close 48 0x98b698739671862176219740914086b961a587a396a390a38193a98398738273217391436352a3414031a62132a0a94098409740914084a743a761a587a35273a0738073a653765363525371a341403143a7a675a273527375a1a471a051a341
private theorem box27686_29_gram2262_checked : box27686_29_gram2262.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2260_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2262_run (by decide +kernel)

def box27686_29_gram2260 : Tree 12 := .split 13 0xa9409073974032a02173a0736372a34140313270537143717031 1 10 (147453632121714) box27686_29_gram2261 box27686_29_gram2262
private theorem box27686_29_gram2260_checked : box27686_29_gram2260.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2259_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2260_run box27686_29_gram2260_left_eq box27686_29_gram2260_right_eq box27686_29_gram2261_checked box27686_29_gram2262_checked

private def box27686_29_gram2263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2259_right.bind (run row27686Orientation.signs 9 0x217363724031327063715371437132717031))).map Grid.toRows)
private def box27686_29_gram2263_run0 : Option (Grid 12) := box27686_29_gram2263_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2263_run0_eq : (box27686_29_gram2259_right.bind (run row27686Orientation.signs 9 0x217363724031327063715371437132717031)) = box27686_29_gram2263_run0 := by decide +kernel

private theorem box27686_29_gram2263_run : box27686_29_gram2259_right.bind (run row27686Orientation.signs 9 0x217363724031327063715371437132717031) = box27686_29_gram2263_run0 :=
  box27686_29_gram2263_run0_eq

private def box27686_29_gram2263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2263_run0 0 0 1 10 (147453632121714) false).map Grid.toRows)
private def box27686_29_gram2263_left : Option (Grid 12) := box27686_29_gram2263_leftRows.map Grid.ofRows
private theorem box27686_29_gram2263_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2263_run0 0 0 1 10 (147453632121714) false = box27686_29_gram2263_left := by decide +kernel

private def box27686_29_gram2263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2263_run0 0 0 1 10 (147453632121714) true).map Grid.toRows)
private def box27686_29_gram2263_right : Option (Grid 12) := box27686_29_gram2263_rightRows.map Grid.ofRows
private theorem box27686_29_gram2263_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2263_run0 0 0 1 10 (147453632121714) true = box27686_29_gram2263_right := by decide +kernel

private def box27686_29_gram2264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2263_left.bind (run row27686Orientation.signs 32 0x862186b996b861a598a396a38193a983827391436352a341a621862132a021a0a940914086b943a761a587a396a382a390a38193a9839873a27382735273a073a653914363525371a341a9409840974084a743a7a67587a380a35273a07375a182a1a471a051a341))).map Grid.toRows)
private def box27686_29_gram2264_run0 : Option (Grid 12) := box27686_29_gram2264_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2264_run0_eq : (box27686_29_gram2263_left.bind (run row27686Orientation.signs 32 0x862186b996b861a598a396a38193a983827391436352a341a621862132a021a0a940914086b943a761a587a396a382a390a38193a9839873a27382735273a073a653914363525371a341a9409840974084a743a7a67587a380a35273a07375a182a1a471a051a341)) = box27686_29_gram2264_run0 := by decide +kernel

private def box27686_29_gram2264_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2264_run0.bind (run row27686Orientation.signs 20 0x862186b996b861a598a396a38193a983827391436352a341a621862132a021a0a940914086b943a7))).map Grid.toRows)
private def box27686_29_gram2264_run32 : Option (Grid 12) := box27686_29_gram2264_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2264_run32_eq : (box27686_29_gram2264_run0.bind (run row27686Orientation.signs 20 0x862186b996b861a598a396a38193a983827391436352a341a621862132a021a0a940914086b943a7)) = box27686_29_gram2264_run32 := by decide +kernel

private theorem box27686_29_gram2264_run : box27686_29_gram2263_left.bind (run row27686Orientation.signs 52 0x862186b996b861a598a396a38193a983827391436352a341a621862132a021a0a940914086b943a761a587a396a382a390a38193a9839873a27382735273a073a653914363525371a341a9409840974084a743a7a67587a380a35273a07375a182a1a471a051a341) = box27686_29_gram2264_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x862186b996b861a598a396a38193a983827391436352a341a621862132a021a0a940914086b943a761a587a396a382a390a38193a9839873a27382735273a073a653914363525371a341a9409840974084a743a7a67587a380a35273a07375a182a1a471a051a341 box27686_29_gram2264_run0_eq (box27686_29_gram2264_run32_eq)

def box27686_29_gram2264 : Tree 12 := .close 52 0x862186b996b861a598a396a38193a983827391436352a341a621862132a021a0a940914086b943a761a587a396a382a390a38193a9839873a27382735273a073a653914363525371a341a9409840974084a743a7a67587a380a35273a07375a182a1a471a051a341
private theorem box27686_29_gram2264_checked : box27686_29_gram2264.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2263_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2264_run (by decide +kernel)

private def box27686_29_gram2265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2263_right.bind (run row27686Orientation.signs 32 0x98b69873967186217621974086b961a587a396a3819398738273217391436352a3414031a62132a021a0a9409840974084a743a761a587a390a3a27352738073a65363525371a341403132a0a94043a7a6755273a073765375a1a471a051a341))).map Grid.toRows)
private def box27686_29_gram2265_run0 : Option (Grid 12) := box27686_29_gram2265_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2265_run0_eq : (box27686_29_gram2263_right.bind (run row27686Orientation.signs 32 0x98b69873967186217621974086b961a587a396a3819398738273217391436352a3414031a62132a021a0a9409840974084a743a761a587a390a3a27352738073a65363525371a341403132a0a94043a7a6755273a073765375a1a471a051a341)) = box27686_29_gram2265_run0 := by decide +kernel

private def box27686_29_gram2265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2265_run0.bind (run row27686Orientation.signs 16 0x98b69873967186217621974086b961a587a396a3819398738273217391436352))).map Grid.toRows)
private def box27686_29_gram2265_run32 : Option (Grid 12) := box27686_29_gram2265_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2265_run32_eq : (box27686_29_gram2265_run0.bind (run row27686Orientation.signs 16 0x98b69873967186217621974086b961a587a396a3819398738273217391436352)) = box27686_29_gram2265_run32 := by decide +kernel

private theorem box27686_29_gram2265_run : box27686_29_gram2263_right.bind (run row27686Orientation.signs 48 0x98b69873967186217621974086b961a587a396a3819398738273217391436352a3414031a62132a021a0a9409840974084a743a761a587a390a3a27352738073a65363525371a341403132a0a94043a7a6755273a073765375a1a471a051a341) = box27686_29_gram2265_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x98b69873967186217621974086b961a587a396a3819398738273217391436352a3414031a62132a021a0a9409840974084a743a761a587a390a3a27352738073a65363525371a341403132a0a94043a7a6755273a073765375a1a471a051a341 box27686_29_gram2265_run0_eq (box27686_29_gram2265_run32_eq)

def box27686_29_gram2265 : Tree 12 := .close 48 0x98b69873967186217621974086b961a587a396a3819398738273217391436352a3414031a62132a021a0a9409840974084a743a761a587a390a3a27352738073a65363525371a341403132a0a94043a7a6755273a073765375a1a471a051a341
private theorem box27686_29_gram2265_checked : box27686_29_gram2265.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2263_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2265_run (by decide +kernel)

def box27686_29_gram2263 : Tree 12 := .split 9 0x217363724031327063715371437132717031 1 10 (147453632121714) box27686_29_gram2264 box27686_29_gram2265
private theorem box27686_29_gram2263_checked : box27686_29_gram2263.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2259_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2263_run box27686_29_gram2263_left_eq box27686_29_gram2263_right_eq box27686_29_gram2264_checked box27686_29_gram2265_checked

def box27686_29_gram2259 : Tree 12 := .split 6 0xa051507375a1a47163719741 3 7 (50748420181868) box27686_29_gram2260 box27686_29_gram2263
private theorem box27686_29_gram2259_checked : box27686_29_gram2259.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2258_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2259_run box27686_29_gram2259_left_eq box27686_29_gram2259_right_eq box27686_29_gram2260_checked box27686_29_gram2263_checked

private def box27686_29_gram2266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2258_right.bind (run row27686Orientation.signs 7 0xa341403187a175a1a47143719741))).map Grid.toRows)
private def box27686_29_gram2266_run0 : Option (Grid 12) := box27686_29_gram2266_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2266_run0_eq : (box27686_29_gram2258_right.bind (run row27686Orientation.signs 7 0xa341403187a175a1a47143719741)) = box27686_29_gram2266_run0 := by decide +kernel

private theorem box27686_29_gram2266_run : box27686_29_gram2258_right.bind (run row27686Orientation.signs 7 0xa341403187a175a1a47143719741) = box27686_29_gram2266_run0 :=
  box27686_29_gram2266_run0_eq

private def box27686_29_gram2266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2266_run0 0 0 3 7 (50748420181868) false).map Grid.toRows)
private def box27686_29_gram2266_left : Option (Grid 12) := box27686_29_gram2266_leftRows.map Grid.ofRows
private theorem box27686_29_gram2266_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2266_run0 0 0 3 7 (50748420181868) false = box27686_29_gram2266_left := by decide +kernel

private def box27686_29_gram2266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2266_run0 0 0 3 7 (50748420181868) true).map Grid.toRows)
private def box27686_29_gram2266_right : Option (Grid 12) := box27686_29_gram2266_rightRows.map Grid.ofRows
private theorem box27686_29_gram2266_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2266_run0 0 0 3 7 (50748420181868) true = box27686_29_gram2266_right := by decide +kernel

private def box27686_29_gram2267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2266_left.bind (run row27686Orientation.signs 32 0x9861862186b996b898b661a5819396718261a6218621762186b996b898b661a59671a6218621762186b961a5819398739671a62176219740914061a5a62161a5a27382739143904376a2a3414031a62143a761a587a3a341a62143a761a5a273a6536352a341984043a7849352732173807390436372a34140313270984084a743a787a3807353717031))).map Grid.toRows)
private def box27686_29_gram2267_run0 : Option (Grid 12) := box27686_29_gram2267_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2267_run0_eq : (box27686_29_gram2266_left.bind (run row27686Orientation.signs 32 0x9861862186b996b898b661a5819396718261a6218621762186b996b898b661a59671a6218621762186b961a5819398739671a62176219740914061a5a62161a5a27382739143904376a2a3414031a62143a761a587a3a341a62143a761a5a273a6536352a341984043a7849352732173807390436372a34140313270984084a743a787a3807353717031)) = box27686_29_gram2267_run0 := by decide +kernel

private def box27686_29_gram2267_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2267_run0.bind (run row27686Orientation.signs 32 0x9861862186b996b898b661a5819396718261a6218621762186b996b898b661a59671a6218621762186b961a5819398739671a62176219740914061a5a62161a5a27382739143904376a2))).map Grid.toRows)
private def box27686_29_gram2267_run32 : Option (Grid 12) := box27686_29_gram2267_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2267_run32_eq : (box27686_29_gram2267_run0.bind (run row27686Orientation.signs 32 0x9861862186b996b898b661a5819396718261a6218621762186b996b898b661a59671a6218621762186b961a5819398739671a62176219740914061a5a62161a5a27382739143904376a2)) = box27686_29_gram2267_run32 := by decide +kernel

private def box27686_29_gram2267_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2267_run32.bind (run row27686Orientation.signs 5 0x9861862186b996b898b6))).map Grid.toRows)
private def box27686_29_gram2267_run64 : Option (Grid 12) := box27686_29_gram2267_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2267_run64_eq : (box27686_29_gram2267_run32.bind (run row27686Orientation.signs 5 0x9861862186b996b898b6)) = box27686_29_gram2267_run64 := by decide +kernel

private theorem box27686_29_gram2267_run : box27686_29_gram2266_left.bind (run row27686Orientation.signs 69 0x9861862186b996b898b661a5819396718261a6218621762186b996b898b661a59671a6218621762186b961a5819398739671a62176219740914061a5a62161a5a27382739143904376a2a3414031a62143a761a587a3a341a62143a761a5a273a6536352a341984043a7849352732173807390436372a34140313270984084a743a787a3807353717031) = box27686_29_gram2267_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x9861862186b996b898b661a5819396718261a6218621762186b996b898b661a59671a6218621762186b961a5819398739671a62176219740914061a5a62161a5a27382739143904376a2a3414031a62143a761a587a3a341a62143a761a5a273a6536352a341984043a7849352732173807390436372a34140313270984084a743a787a3807353717031 box27686_29_gram2267_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x9861862186b996b898b661a5819396718261a6218621762186b996b898b661a59671a6218621762186b961a5819398739671a62176219740914061a5a62161a5a27382739143904376a2 box27686_29_gram2267_run32_eq (box27686_29_gram2267_run64_eq))

def box27686_29_gram2267 : Tree 12 := .close 69 0x9861862186b996b898b661a5819396718261a6218621762186b996b898b661a59671a6218621762186b961a5819398739671a62176219740914061a5a62161a5a27382739143904376a2a3414031a62143a761a587a3a341a62143a761a5a273a6536352a341984043a7849352732173807390436372a34140313270984084a743a787a3807353717031
private theorem box27686_29_gram2267_checked : box27686_29_gram2267.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2266_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2267_run (by decide +kernel)

private def box27686_29_gram2268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2266_right.bind (run row27686Orientation.signs 32 0x81628691826186b996b898b661a581939671a6218621762186b996b898b661a598739671a62186217621974086b961a581939873a27382739143904396714031a62176219740914043a761a587a391439043a3414031a62143a761a5a62161a5a62161a5a273a341a62143a761a5a65376536352a341984084a743a787a38493a27352732173807390436372a34140313270984084a743a787a3807353717031))).map Grid.toRows)
private def box27686_29_gram2268_run0 : Option (Grid 12) := box27686_29_gram2268_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2268_run0_eq : (box27686_29_gram2266_right.bind (run row27686Orientation.signs 32 0x81628691826186b996b898b661a581939671a6218621762186b996b898b661a598739671a62186217621974086b961a581939873a27382739143904396714031a62176219740914043a761a587a391439043a3414031a62143a761a5a62161a5a62161a5a273a341a62143a761a5a65376536352a341984084a743a787a38493a27352732173807390436372a34140313270984084a743a787a3807353717031)) = box27686_29_gram2268_run0 := by decide +kernel

private def box27686_29_gram2268_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2268_run0.bind (run row27686Orientation.signs 32 0x81628691826186b996b898b661a581939671a6218621762186b996b898b661a598739671a62186217621974086b961a581939873a27382739143904396714031a62176219740914043a761a587a391439043a3414031a62143a761a5a62161a5))).map Grid.toRows)
private def box27686_29_gram2268_run32 : Option (Grid 12) := box27686_29_gram2268_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2268_run32_eq : (box27686_29_gram2268_run0.bind (run row27686Orientation.signs 32 0x81628691826186b996b898b661a581939671a6218621762186b996b898b661a598739671a62186217621974086b961a581939873a27382739143904396714031a62176219740914043a761a587a391439043a3414031a62143a761a5a62161a5)) = box27686_29_gram2268_run32 := by decide +kernel

private def box27686_29_gram2268_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2268_run32.bind (run row27686Orientation.signs 16 0x81628691826186b996b898b661a581939671a6218621762186b996b898b661a5))).map Grid.toRows)
private def box27686_29_gram2268_run64 : Option (Grid 12) := box27686_29_gram2268_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2268_run64_eq : (box27686_29_gram2268_run32.bind (run row27686Orientation.signs 16 0x81628691826186b996b898b661a581939671a6218621762186b996b898b661a5)) = box27686_29_gram2268_run64 := by decide +kernel

private theorem box27686_29_gram2268_run : box27686_29_gram2266_right.bind (run row27686Orientation.signs 80 0x81628691826186b996b898b661a581939671a6218621762186b996b898b661a598739671a62186217621974086b961a581939873a27382739143904396714031a62176219740914043a761a587a391439043a3414031a62143a761a5a62161a5a62161a5a273a341a62143a761a5a65376536352a341984084a743a787a38493a27352732173807390436372a34140313270984084a743a787a3807353717031) = box27686_29_gram2268_run64 :=
  run_from_eq row27686Orientation.signs 32 48 0x81628691826186b996b898b661a581939671a6218621762186b996b898b661a598739671a62186217621974086b961a581939873a27382739143904396714031a62176219740914043a761a587a391439043a3414031a62143a761a5a62161a5a62161a5a273a341a62143a761a5a65376536352a341984084a743a787a38493a27352732173807390436372a34140313270984084a743a787a3807353717031 box27686_29_gram2268_run0_eq (run_from_eq row27686Orientation.signs 32 16 0x81628691826186b996b898b661a581939671a6218621762186b996b898b661a598739671a62186217621974086b961a581939873a27382739143904396714031a62176219740914043a761a587a391439043a3414031a62143a761a5a62161a5 box27686_29_gram2268_run32_eq (box27686_29_gram2268_run64_eq))

def box27686_29_gram2268 : Tree 12 := .close 80 0x81628691826186b996b898b661a581939671a6218621762186b996b898b661a598739671a62186217621974086b961a581939873a27382739143904396714031a62176219740914043a761a587a391439043a3414031a62143a761a5a62161a5a62161a5a273a341a62143a761a5a65376536352a341984084a743a787a38493a27352732173807390436372a34140313270984084a743a787a3807353717031
private theorem box27686_29_gram2268_checked : box27686_29_gram2268.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2266_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2268_run (by decide +kernel)

def box27686_29_gram2266 : Tree 12 := .split 7 0xa341403187a175a1a47143719741 3 7 (50748420181868) box27686_29_gram2267 box27686_29_gram2268
private theorem box27686_29_gram2266_checked : box27686_29_gram2266.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2258_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2266_run box27686_29_gram2266_left_eq box27686_29_gram2266_right_eq box27686_29_gram2267_checked box27686_29_gram2268_checked

def box27686_29_gram2258 : Tree 12 := .split 5 0x9140403143a7a341a471 1 7 (-84480856542188) box27686_29_gram2259 box27686_29_gram2266
private theorem box27686_29_gram2258_checked : box27686_29_gram2258.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2257_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2258_run box27686_29_gram2258_left_eq box27686_29_gram2258_right_eq box27686_29_gram2259_checked box27686_29_gram2266_checked

private def box27686_29_gram2269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2257_right.bind (run row27686Orientation.signs 8 0x87a1914087a3a341403143a7a471a341))).map Grid.toRows)
private def box27686_29_gram2269_run0 : Option (Grid 12) := box27686_29_gram2269_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2269_run0_eq : (box27686_29_gram2257_right.bind (run row27686Orientation.signs 8 0x87a1914087a3a341403143a7a471a341)) = box27686_29_gram2269_run0 := by decide +kernel

private theorem box27686_29_gram2269_run : box27686_29_gram2257_right.bind (run row27686Orientation.signs 8 0x87a1914087a3a341403143a7a471a341) = box27686_29_gram2269_run0 :=
  box27686_29_gram2269_run0_eq

private def box27686_29_gram2269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2269_run0 0 0 1 7 (-84480856542188) false).map Grid.toRows)
private def box27686_29_gram2269_left : Option (Grid 12) := box27686_29_gram2269_leftRows.map Grid.ofRows
private theorem box27686_29_gram2269_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2269_run0 0 0 1 7 (-84480856542188) false = box27686_29_gram2269_left := by decide +kernel

private def box27686_29_gram2269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2269_run0 0 0 1 7 (-84480856542188) true).map Grid.toRows)
private def box27686_29_gram2269_right : Option (Grid 12) := box27686_29_gram2269_rightRows.map Grid.ofRows
private theorem box27686_29_gram2269_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2269_run0 0 0 1 7 (-84480856542188) true = box27686_29_gram2269_right := by decide +kernel

private def box27686_29_gram2270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2269_left.bind (run row27686Orientation.signs 27 0xa273a34132a0a27332a043a7a273a051a341503132a043a7a2735371a051a3413270984084a7a6758073507375a1a471437197417031))).map Grid.toRows)
private def box27686_29_gram2270_run0 : Option (Grid 12) := box27686_29_gram2270_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2270_run0_eq : (box27686_29_gram2269_left.bind (run row27686Orientation.signs 27 0xa273a34132a0a27332a043a7a273a051a341503132a043a7a2735371a051a3413270984084a7a6758073507375a1a471437197417031)) = box27686_29_gram2270_run0 := by decide +kernel

private theorem box27686_29_gram2270_run : box27686_29_gram2269_left.bind (run row27686Orientation.signs 27 0xa273a34132a0a27332a043a7a273a051a341503132a043a7a2735371a051a3413270984084a7a6758073507375a1a471437197417031) = box27686_29_gram2270_run0 :=
  box27686_29_gram2270_run0_eq

private def box27686_29_gram2270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2270_run0 0 0 3 7 (50748420181868) false).map Grid.toRows)
private def box27686_29_gram2270_left : Option (Grid 12) := box27686_29_gram2270_leftRows.map Grid.ofRows
private theorem box27686_29_gram2270_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2270_run0 0 0 3 7 (50748420181868) false = box27686_29_gram2270_left := by decide +kernel

private def box27686_29_gram2270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2270_run0 0 0 3 7 (50748420181868) true).map Grid.toRows)
private def box27686_29_gram2270_right : Option (Grid 12) := box27686_29_gram2270_rightRows.map Grid.ofRows
private theorem box27686_29_gram2270_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2270_run0 0 0 3 7 (50748420181868) true = box27686_29_gram2270_right := by decide +kernel

private def box27686_29_gram2271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2270_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671862176216321974086b961a590a38193987382739671a621762161a587a37692a62192a0a9409740914061a592a3a273a073a653914390436352a341403132a0a94043a752732173a07390436372a3414031327043717031))).map Grid.toRows)
private def box27686_29_gram2271_run0 : Option (Grid 12) := box27686_29_gram2271_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2271_run0_eq : (box27686_29_gram2270_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671862176216321974086b961a590a38193987382739671a621762161a587a37692a62192a0a9409740914061a592a3a273a073a653914390436352a341403132a0a94043a752732173a07390436372a3414031327043717031)) = box27686_29_gram2271_run0 := by decide +kernel

private def box27686_29_gram2271_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2271_run0.bind (run row27686Orientation.signs 17 0x63b996b8b39898b69671862176216321974086b961a590a38193987382739671a621))).map Grid.toRows)
private def box27686_29_gram2271_run32 : Option (Grid 12) := box27686_29_gram2271_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2271_run32_eq : (box27686_29_gram2271_run0.bind (run row27686Orientation.signs 17 0x63b996b8b39898b69671862176216321974086b961a590a38193987382739671a621)) = box27686_29_gram2271_run32 := by decide +kernel

private theorem box27686_29_gram2271_run : box27686_29_gram2270_left.bind (run row27686Orientation.signs 49 0x63b996b8b39898b69671862176216321974086b961a590a38193987382739671a621762161a587a37692a62192a0a9409740914061a592a3a273a073a653914390436352a341403132a0a94043a752732173a07390436372a3414031327043717031) = box27686_29_gram2271_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x63b996b8b39898b69671862176216321974086b961a590a38193987382739671a621762161a587a37692a62192a0a9409740914061a592a3a273a073a653914390436352a341403132a0a94043a752732173a07390436372a3414031327043717031 box27686_29_gram2271_run0_eq (box27686_29_gram2271_run32_eq)

def box27686_29_gram2271 : Tree 12 := .close 49 0x63b996b8b39898b69671862176216321974086b961a590a38193987382739671a621762161a587a37692a62192a0a9409740914061a592a3a273a073a653914390436352a341403132a0a94043a752732173a07390436372a3414031327043717031
private theorem box27686_29_gram2271_checked : box27686_29_gram2271.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2270_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2271_run (by decide +kernel)

private def box27686_29_gram2272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2270_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186217621632132a086b961a581939873a273827321739671a621762132a0974061a587a3a273217391439043a3414031a62132a043a761a5a2732173a073a65376536352a34132a043a7a2735273a0736372a34132a043a7a273a073637153713271703132a0))).map Grid.toRows)
private def box27686_29_gram2272_run0 : Option (Grid 12) := box27686_29_gram2272_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2272_run0_eq : (box27686_29_gram2270_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186217621632132a086b961a581939873a273827321739671a621762132a0974061a587a3a273217391439043a3414031a62132a043a761a5a2732173a073a65376536352a34132a043a7a2735273a0736372a34132a043a7a273a073637153713271703132a0)) = box27686_29_gram2272_run0 := by decide +kernel

private def box27686_29_gram2272_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2272_run0.bind (run row27686Orientation.signs 24 0x63b996b8b39898b6967186217621632132a086b961a581939873a273827321739671a621762132a0974061a587a3a273))).map Grid.toRows)
private def box27686_29_gram2272_run32 : Option (Grid 12) := box27686_29_gram2272_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2272_run32_eq : (box27686_29_gram2272_run0.bind (run row27686Orientation.signs 24 0x63b996b8b39898b6967186217621632132a086b961a581939873a273827321739671a621762132a0974061a587a3a273)) = box27686_29_gram2272_run32 := by decide +kernel

private theorem box27686_29_gram2272_run : box27686_29_gram2270_right.bind (run row27686Orientation.signs 56 0x63b996b8b39898b6967186217621632132a086b961a581939873a273827321739671a621762132a0974061a587a3a273217391439043a3414031a62132a043a761a5a2732173a073a65376536352a34132a043a7a2735273a0736372a34132a043a7a273a073637153713271703132a0) = box27686_29_gram2272_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x63b996b8b39898b6967186217621632132a086b961a581939873a273827321739671a621762132a0974061a587a3a273217391439043a3414031a62132a043a761a5a2732173a073a65376536352a34132a043a7a2735273a0736372a34132a043a7a273a073637153713271703132a0 box27686_29_gram2272_run0_eq (box27686_29_gram2272_run32_eq)

def box27686_29_gram2272 : Tree 12 := .close 56 0x63b996b8b39898b6967186217621632132a086b961a581939873a273827321739671a621762132a0974061a587a3a273217391439043a3414031a62132a043a761a5a2732173a073a65376536352a34132a043a7a2735273a0736372a34132a043a7a273a073637153713271703132a0
private theorem box27686_29_gram2272_checked : box27686_29_gram2272.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2270_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2272_run (by decide +kernel)

def box27686_29_gram2270 : Tree 12 := .split 27 0xa273a34132a0a27332a043a7a273a051a341503132a043a7a2735371a051a3413270984084a7a6758073507375a1a471437197417031 3 7 (50748420181868) box27686_29_gram2271 box27686_29_gram2272
private theorem box27686_29_gram2270_checked : box27686_29_gram2270.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2269_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2270_run box27686_29_gram2270_left_eq box27686_29_gram2270_right_eq box27686_29_gram2271_checked box27686_29_gram2272_checked

private def box27686_29_gram2273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2269_right.bind (run row27686Orientation.signs 11 0x9741984084a7a3414031807387a175a1a47143717031))).map Grid.toRows)
private def box27686_29_gram2273_run0 : Option (Grid 12) := box27686_29_gram2273_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2273_run0_eq : (box27686_29_gram2269_right.bind (run row27686Orientation.signs 11 0x9741984084a7a3414031807387a175a1a47143717031)) = box27686_29_gram2273_run0 := by decide +kernel

private theorem box27686_29_gram2273_run : box27686_29_gram2269_right.bind (run row27686Orientation.signs 11 0x9741984084a7a3414031807387a175a1a47143717031) = box27686_29_gram2273_run0 :=
  box27686_29_gram2273_run0_eq

private def box27686_29_gram2273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2273_run0 0 0 3 7 (50748420181868) false).map Grid.toRows)
private def box27686_29_gram2273_left : Option (Grid 12) := box27686_29_gram2273_leftRows.map Grid.ofRows
private theorem box27686_29_gram2273_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2273_run0 0 0 3 7 (50748420181868) false = box27686_29_gram2273_left := by decide +kernel

private def box27686_29_gram2273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2273_run0 0 0 3 7 (50748420181868) true).map Grid.toRows)
private def box27686_29_gram2273_right : Option (Grid 12) := box27686_29_gram2273_rightRows.map Grid.ofRows
private theorem box27686_29_gram2273_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2273_run0 0 0 3 7 (50748420181868) true = box27686_29_gram2273_right := by decide +kernel

private def box27686_29_gram2274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2273_left.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b961a581939873827391439671a621762161a587a37692a62192a0a940974043a761a5a2732173a073a653914390436352a3414031327043a752736372537170313270))).map Grid.toRows)
private def box27686_29_gram2274_run0 : Option (Grid 12) := box27686_29_gram2274_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2274_run0_eq : (box27686_29_gram2273_left.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b961a581939873827391439671a621762161a587a37692a62192a0a940974043a761a5a2732173a073a653914390436352a3414031327043a752736372537170313270)) = box27686_29_gram2274_run0 := by decide +kernel

private def box27686_29_gram2274_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2274_run0.bind (run row27686Orientation.signs 7 0x96b898b696718621762186b961a5))).map Grid.toRows)
private def box27686_29_gram2274_run32 : Option (Grid 12) := box27686_29_gram2274_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2274_run32_eq : (box27686_29_gram2274_run0.bind (run row27686Orientation.signs 7 0x96b898b696718621762186b961a5)) = box27686_29_gram2274_run32 := by decide +kernel

private theorem box27686_29_gram2274_run : box27686_29_gram2273_left.bind (run row27686Orientation.signs 39 0x96b898b696718621762186b961a581939873827391439671a621762161a587a37692a62192a0a940974043a761a5a2732173a073a653914390436352a3414031327043a752736372537170313270) = box27686_29_gram2274_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x96b898b696718621762186b961a581939873827391439671a621762161a587a37692a62192a0a940974043a761a5a2732173a073a653914390436352a3414031327043a752736372537170313270 box27686_29_gram2274_run0_eq (box27686_29_gram2274_run32_eq)

def box27686_29_gram2274 : Tree 12 := .close 39 0x96b898b696718621762186b961a581939873827391439671a621762161a587a37692a62192a0a940974043a761a5a2732173a073a653914390436352a3414031327043a752736372537170313270
private theorem box27686_29_gram2274_checked : box27686_29_gram2274.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2273_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2274_run (by decide +kernel)

private def box27686_29_gram2275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2273_right.bind (run row27686Orientation.signs 32 0x96b898b69873967186217621974086b961a5819398738273914390439671a621762161a57692a62192a0974043a761a587a392a3a2732173a653914390436352a34140313270a94043a75273a0736372537170313270))).map Grid.toRows)
private def box27686_29_gram2275_run0 : Option (Grid 12) := box27686_29_gram2275_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2275_run0_eq : (box27686_29_gram2273_right.bind (run row27686Orientation.signs 32 0x96b898b69873967186217621974086b961a5819398738273914390439671a621762161a57692a62192a0974043a761a587a392a3a2732173a653914390436352a34140313270a94043a75273a0736372537170313270)) = box27686_29_gram2275_run0 := by decide +kernel

private def box27686_29_gram2275_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2275_run0.bind (run row27686Orientation.signs 11 0x96b898b69873967186217621974086b961a581939873))).map Grid.toRows)
private def box27686_29_gram2275_run32 : Option (Grid 12) := box27686_29_gram2275_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2275_run32_eq : (box27686_29_gram2275_run0.bind (run row27686Orientation.signs 11 0x96b898b69873967186217621974086b961a581939873)) = box27686_29_gram2275_run32 := by decide +kernel

private theorem box27686_29_gram2275_run : box27686_29_gram2273_right.bind (run row27686Orientation.signs 43 0x96b898b69873967186217621974086b961a5819398738273914390439671a621762161a57692a62192a0974043a761a587a392a3a2732173a653914390436352a34140313270a94043a75273a0736372537170313270) = box27686_29_gram2275_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x96b898b69873967186217621974086b961a5819398738273914390439671a621762161a57692a62192a0974043a761a587a392a3a2732173a653914390436352a34140313270a94043a75273a0736372537170313270 box27686_29_gram2275_run0_eq (box27686_29_gram2275_run32_eq)

def box27686_29_gram2275 : Tree 12 := .close 43 0x96b898b69873967186217621974086b961a5819398738273914390439671a621762161a57692a62192a0974043a761a587a392a3a2732173a653914390436352a34140313270a94043a75273a0736372537170313270
private theorem box27686_29_gram2275_checked : box27686_29_gram2275.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2273_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2275_run (by decide +kernel)

def box27686_29_gram2273 : Tree 12 := .split 11 0x9741984084a7a3414031807387a175a1a47143717031 3 7 (50748420181868) box27686_29_gram2274 box27686_29_gram2275
private theorem box27686_29_gram2273_checked : box27686_29_gram2273.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2269_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2273_run box27686_29_gram2273_left_eq box27686_29_gram2273_right_eq box27686_29_gram2274_checked box27686_29_gram2275_checked

def box27686_29_gram2269 : Tree 12 := .split 8 0x87a1914087a3a341403143a7a471a341 1 7 (-84480856542188) box27686_29_gram2270 box27686_29_gram2273
private theorem box27686_29_gram2269_checked : box27686_29_gram2269.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2257_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2269_run box27686_29_gram2269_left_eq box27686_29_gram2269_right_eq box27686_29_gram2270_checked box27686_29_gram2273_checked

def box27686_29_gram2257 : Tree 12 := .split 3 0x923032707031 1 10 (153078703905422) box27686_29_gram2258 box27686_29_gram2269
theorem box27686_29_gram2257_checked : box27686_29_gram2257.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2256_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2257_run box27686_29_gram2257_left_eq box27686_29_gram2257_right_eq box27686_29_gram2258_checked box27686_29_gram2269_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
