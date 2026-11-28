module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_27_gram1909_run : box27686_27_gram1893_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1893_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1893_right

private def box27686_27_gram1909_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1893_right 0 0 1 10 (152481891742644) false).map Grid.toRows)
private def box27686_27_gram1909_left : Option (Grid 12) := box27686_27_gram1909_leftRows.map Grid.ofRows
private theorem box27686_27_gram1909_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1893_right 0 0 1 10 (152481891742644) false = box27686_27_gram1909_left := by decide +kernel

private def box27686_27_gram1909_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1893_right 0 0 1 10 (152481891742644) true).map Grid.toRows)
private def box27686_27_gram1909_right : Option (Grid 12) := box27686_27_gram1909_rightRows.map Grid.ofRows
private theorem box27686_27_gram1909_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1893_right 0 0 1 10 (152481891742644) true = box27686_27_gram1909_right := by decide +kernel

private def box27686_27_gram1910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1909_left.bind (run row27686Orientation.signs 6 0x403143a787a3a34187a1a471))).map Grid.toRows)
private def box27686_27_gram1910_run0 : Option (Grid 12) := box27686_27_gram1910_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1910_run0_eq : (box27686_27_gram1909_left.bind (run row27686Orientation.signs 6 0x403143a787a3a34187a1a471)) = box27686_27_gram1910_run0 := by decide +kernel

private theorem box27686_27_gram1910_run : box27686_27_gram1909_left.bind (run row27686Orientation.signs 6 0x403143a787a3a34187a1a471) = box27686_27_gram1910_run0 :=
  box27686_27_gram1910_run0_eq

private def box27686_27_gram1910_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1910_run0 0 0 1 7 (-84162388267941) false).map Grid.toRows)
private def box27686_27_gram1910_left : Option (Grid 12) := box27686_27_gram1910_leftRows.map Grid.ofRows
private theorem box27686_27_gram1910_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1910_run0 0 0 1 7 (-84162388267941) false = box27686_27_gram1910_left := by decide +kernel

private def box27686_27_gram1910_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1910_run0 0 0 1 7 (-84162388267941) true).map Grid.toRows)
private def box27686_27_gram1910_right : Option (Grid 12) := box27686_27_gram1910_rightRows.map Grid.ofRows
private theorem box27686_27_gram1910_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1910_run0 0 0 1 7 (-84162388267941) true = box27686_27_gram1910_right := by decide +kernel

private def box27686_27_gram1911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1910_left.bind (run row27686Orientation.signs 19 0x984084a787a380a38493a073a051a3414031984084a78073507375a1a4716371437197317031))).map Grid.toRows)
private def box27686_27_gram1911_run0 : Option (Grid 12) := box27686_27_gram1911_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1911_run0_eq : (box27686_27_gram1910_left.bind (run row27686Orientation.signs 19 0x984084a787a380a38493a073a051a3414031984084a78073507375a1a4716371437197317031)) = box27686_27_gram1911_run0 := by decide +kernel

private theorem box27686_27_gram1911_run : box27686_27_gram1910_left.bind (run row27686Orientation.signs 19 0x984084a787a380a38493a073a051a3414031984084a78073507375a1a4716371437197317031) = box27686_27_gram1911_run0 :=
  box27686_27_gram1911_run0_eq

private def box27686_27_gram1911_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1911_run0 0 0 3 7 (38196065456498) false).map Grid.toRows)
private def box27686_27_gram1911_left : Option (Grid 12) := box27686_27_gram1911_leftRows.map Grid.ofRows
private theorem box27686_27_gram1911_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1911_run0 0 0 3 7 (38196065456498) false = box27686_27_gram1911_left := by decide +kernel

private def box27686_27_gram1911_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1911_run0 0 0 3 7 (38196065456498) true).map Grid.toRows)
private def box27686_27_gram1911_right : Option (Grid 12) := box27686_27_gram1911_rightRows.map Grid.ofRows
private theorem box27686_27_gram1911_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1911_run0 0 0 3 7 (38196065456498) true = box27686_27_gram1911_right := by decide +kernel

private def box27686_27_gram1912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1911_left.bind (run row27686Orientation.signs 16 0x87939873a940974090a340313270a94087a3a073914363725371437170313270))).map Grid.toRows)
private def box27686_27_gram1912_run0 : Option (Grid 12) := box27686_27_gram1912_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1912_run0_eq : (box27686_27_gram1911_left.bind (run row27686Orientation.signs 16 0x87939873a940974090a340313270a94087a3a073914363725371437170313270)) = box27686_27_gram1912_run0 := by decide +kernel

private theorem box27686_27_gram1912_run : box27686_27_gram1911_left.bind (run row27686Orientation.signs 16 0x87939873a940974090a340313270a94087a3a073914363725371437170313270) = box27686_27_gram1912_run0 :=
  box27686_27_gram1912_run0_eq

private def box27686_27_gram1912_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1912_run0 0 0 1 10 (146834082333351) false).map Grid.toRows)
private def box27686_27_gram1912_left : Option (Grid 12) := box27686_27_gram1912_leftRows.map Grid.ofRows
private theorem box27686_27_gram1912_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1912_run0 0 0 1 10 (146834082333351) false = box27686_27_gram1912_left := by decide +kernel

private def box27686_27_gram1912_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1912_run0 0 0 1 10 (146834082333351) true).map Grid.toRows)
private def box27686_27_gram1912_right : Option (Grid 12) := box27686_27_gram1912_rightRows.map Grid.ofRows
private theorem box27686_27_gram1912_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1912_run0 0 0 1 10 (146834082333351) true = box27686_27_gram1912_right := by decide +kernel

private def box27686_27_gram1913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1912_left.bind (run row27686Orientation.signs 32 0x96b898b696a598a3987395739571a6218621a94086b961a597a387a396a382a390a38193a9839873a27382732173a073a65363525371a34132a0a94097409140a67587a390a3a983527375a1a471a051a341))).map Grid.toRows)
private def box27686_27_gram1913_run0 : Option (Grid 12) := box27686_27_gram1913_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1913_run0_eq : (box27686_27_gram1912_left.bind (run row27686Orientation.signs 32 0x96b898b696a598a3987395739571a6218621a94086b961a597a387a396a382a390a38193a9839873a27382732173a073a65363525371a34132a0a94097409140a67587a390a3a983527375a1a471a051a341)) = box27686_27_gram1913_run0 := by decide +kernel

private def box27686_27_gram1913_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1913_run0.bind (run row27686Orientation.signs 9 0x96b898b696a598a3987395739571a6218621))).map Grid.toRows)
private def box27686_27_gram1913_run32 : Option (Grid 12) := box27686_27_gram1913_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1913_run32_eq : (box27686_27_gram1913_run0.bind (run row27686Orientation.signs 9 0x96b898b696a598a3987395739571a6218621)) = box27686_27_gram1913_run32 := by decide +kernel

private theorem box27686_27_gram1913_run : box27686_27_gram1912_left.bind (run row27686Orientation.signs 41 0x96b898b696a598a3987395739571a6218621a94086b961a597a387a396a382a390a38193a9839873a27382732173a073a65363525371a34132a0a94097409140a67587a390a3a983527375a1a471a051a341) = box27686_27_gram1913_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x96b898b696a598a3987395739571a6218621a94086b961a597a387a396a382a390a38193a9839873a27382732173a073a65363525371a34132a0a94097409140a67587a390a3a983527375a1a471a051a341 box27686_27_gram1913_run0_eq (box27686_27_gram1913_run32_eq)

def box27686_27_gram1913 : Tree 12 := .close 41 0x96b898b696a598a3987395739571a6218621a94086b961a597a387a396a382a390a38193a9839873a27382732173a073a65363525371a34132a0a94097409140a67587a390a3a983527375a1a471a051a341
private theorem box27686_27_gram1913_checked : box27686_27_gram1913.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1912_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1913_run (by decide +kernel)

private def box27686_27_gram1914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1912_right.bind (run row27686Orientation.signs 32 0x98b698739671862176219740914086b961a587a396a390a38193a98398738273914376926352a3414031a6219740914043a761a587a352732173a653967263525371a341403192a032a0a940974043a7a67592a390a3a983a2735273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_27_gram1914_run0 : Option (Grid 12) := box27686_27_gram1914_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1914_run0_eq : (box27686_27_gram1912_right.bind (run row27686Orientation.signs 32 0x98b698739671862176219740914086b961a587a396a390a38193a98398738273914376926352a3414031a6219740914043a761a587a352732173a653967263525371a341403192a032a0a940974043a7a67592a390a3a983a2735273a07375a1a471a051a341)) = box27686_27_gram1914_run0 := by decide +kernel

private def box27686_27_gram1914_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1914_run0.bind (run row27686Orientation.signs 19 0x98b698739671862176219740914086b961a587a396a390a38193a98398738273914376926352))).map Grid.toRows)
private def box27686_27_gram1914_run32 : Option (Grid 12) := box27686_27_gram1914_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1914_run32_eq : (box27686_27_gram1914_run0.bind (run row27686Orientation.signs 19 0x98b698739671862176219740914086b961a587a396a390a38193a98398738273914376926352)) = box27686_27_gram1914_run32 := by decide +kernel

private theorem box27686_27_gram1914_run : box27686_27_gram1912_right.bind (run row27686Orientation.signs 51 0x98b698739671862176219740914086b961a587a396a390a38193a98398738273914376926352a3414031a6219740914043a761a587a352732173a653967263525371a341403192a032a0a940974043a7a67592a390a3a983a2735273a07375a1a471a051a341) = box27686_27_gram1914_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x98b698739671862176219740914086b961a587a396a390a38193a98398738273914376926352a3414031a6219740914043a761a587a352732173a653967263525371a341403192a032a0a940974043a7a67592a390a3a983a2735273a07375a1a471a051a341 box27686_27_gram1914_run0_eq (box27686_27_gram1914_run32_eq)

def box27686_27_gram1914 : Tree 12 := .close 51 0x98b698739671862176219740914086b961a587a396a390a38193a98398738273914376926352a3414031a6219740914043a761a587a352732173a653967263525371a341403192a032a0a940974043a7a67592a390a3a983a2735273a07375a1a471a051a341
private theorem box27686_27_gram1914_checked : box27686_27_gram1914.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1912_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1914_run (by decide +kernel)

def box27686_27_gram1912 : Tree 12 := .split 16 0x87939873a940974090a340313270a94087a3a073914363725371437170313270 1 10 (146834082333351) box27686_27_gram1913 box27686_27_gram1914
private theorem box27686_27_gram1912_checked : box27686_27_gram1912.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1911_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1912_run box27686_27_gram1912_left_eq box27686_27_gram1912_right_eq box27686_27_gram1913_checked box27686_27_gram1914_checked

private def box27686_27_gram1915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1911_right.bind (run row27686Orientation.signs 16 0x32a0a94090a3a9832173a073a34140313270a940637263715371437170313270))).map Grid.toRows)
private def box27686_27_gram1915_run0 : Option (Grid 12) := box27686_27_gram1915_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1915_run0_eq : (box27686_27_gram1911_right.bind (run row27686Orientation.signs 16 0x32a0a94090a3a9832173a073a34140313270a940637263715371437170313270)) = box27686_27_gram1915_run0 := by decide +kernel

private theorem box27686_27_gram1915_run : box27686_27_gram1911_right.bind (run row27686Orientation.signs 16 0x32a0a94090a3a9832173a073a34140313270a940637263715371437170313270) = box27686_27_gram1915_run0 :=
  box27686_27_gram1915_run0_eq

private def box27686_27_gram1915_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1915_run0 0 0 1 10 (146834082333351) false).map Grid.toRows)
private def box27686_27_gram1915_left : Option (Grid 12) := box27686_27_gram1915_leftRows.map Grid.ofRows
private theorem box27686_27_gram1915_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1915_run0 0 0 1 10 (146834082333351) false = box27686_27_gram1915_left := by decide +kernel

private def box27686_27_gram1915_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1915_run0 0 0 1 10 (146834082333351) true).map Grid.toRows)
private def box27686_27_gram1915_right : Option (Grid 12) := box27686_27_gram1915_rightRows.map Grid.ofRows
private theorem box27686_27_gram1915_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1915_run0 0 0 1 10 (146834082333351) true = box27686_27_gram1915_right := by decide +kernel

private def box27686_27_gram1916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1915_left.bind (run row27686Orientation.signs 32 0x52b6b586b2a3ba83b573a2735273b7928571862192a032a0a940974086b9b39861a5b79498a397a396a392a382a390a38793a9839873a2738273a073a65363525371a341a9409740a67587a390a3a983527375a1a471a051a341))).map Grid.toRows)
private def box27686_27_gram1916_run0 : Option (Grid 12) := box27686_27_gram1916_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1916_run0_eq : (box27686_27_gram1915_left.bind (run row27686Orientation.signs 32 0x52b6b586b2a3ba83b573a2735273b7928571862192a032a0a940974086b9b39861a5b79498a397a396a392a382a390a38793a9839873a2738273a073a65363525371a341a9409740a67587a390a3a983527375a1a471a051a341)) = box27686_27_gram1916_run0 := by decide +kernel

private def box27686_27_gram1916_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1916_run0.bind (run row27686Orientation.signs 13 0x52b6b586b2a3ba83b573a2735273b7928571862192a032a0a940))).map Grid.toRows)
private def box27686_27_gram1916_run32 : Option (Grid 12) := box27686_27_gram1916_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1916_run32_eq : (box27686_27_gram1916_run0.bind (run row27686Orientation.signs 13 0x52b6b586b2a3ba83b573a2735273b7928571862192a032a0a940)) = box27686_27_gram1916_run32 := by decide +kernel

private theorem box27686_27_gram1916_run : box27686_27_gram1915_left.bind (run row27686Orientation.signs 45 0x52b6b586b2a3ba83b573a2735273b7928571862192a032a0a940974086b9b39861a5b79498a397a396a392a382a390a38793a9839873a2738273a073a65363525371a341a9409740a67587a390a3a983527375a1a471a051a341) = box27686_27_gram1916_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x52b6b586b2a3ba83b573a2735273b7928571862192a032a0a940974086b9b39861a5b79498a397a396a392a382a390a38793a9839873a2738273a073a65363525371a341a9409740a67587a390a3a983527375a1a471a051a341 box27686_27_gram1916_run0_eq (box27686_27_gram1916_run32_eq)

def box27686_27_gram1916 : Tree 12 := .close 45 0x52b6b586b2a3ba83b573a2735273b7928571862192a032a0a940974086b9b39861a5b79498a397a396a392a382a390a38793a9839873a2738273a073a65363525371a341a9409740a67587a390a3a983527375a1a471a051a341
private theorem box27686_27_gram1916_checked : box27686_27_gram1916.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1915_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1916_run (by decide +kernel)

private def box27686_27_gram1917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1915_right.bind (run row27686Orientation.signs 32 0x86b996b898b696a5a983987395739571a341a62186219740914086b943a761a587a396a390a38193a9839873a2738273a653914363525371a341403132a0a9409740914043a7a67587a390a3a9835273a07375a182a1a471a051a341))).map Grid.toRows)
private def box27686_27_gram1917_run0 : Option (Grid 12) := box27686_27_gram1917_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1917_run0_eq : (box27686_27_gram1915_right.bind (run row27686Orientation.signs 32 0x86b996b898b696a5a983987395739571a341a62186219740914086b943a761a587a396a390a38193a9839873a2738273a653914363525371a341403132a0a9409740914043a7a67587a390a3a9835273a07375a182a1a471a051a341)) = box27686_27_gram1917_run0 := by decide +kernel

private def box27686_27_gram1917_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1917_run0.bind (run row27686Orientation.signs 14 0x86b996b898b696a5a983987395739571a341a62186219740914086b9))).map Grid.toRows)
private def box27686_27_gram1917_run32 : Option (Grid 12) := box27686_27_gram1917_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1917_run32_eq : (box27686_27_gram1917_run0.bind (run row27686Orientation.signs 14 0x86b996b898b696a5a983987395739571a341a62186219740914086b9)) = box27686_27_gram1917_run32 := by decide +kernel

private theorem box27686_27_gram1917_run : box27686_27_gram1915_right.bind (run row27686Orientation.signs 46 0x86b996b898b696a5a983987395739571a341a62186219740914086b943a761a587a396a390a38193a9839873a2738273a653914363525371a341403132a0a9409740914043a7a67587a390a3a9835273a07375a182a1a471a051a341) = box27686_27_gram1917_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x86b996b898b696a5a983987395739571a341a62186219740914086b943a761a587a396a390a38193a9839873a2738273a653914363525371a341403132a0a9409740914043a7a67587a390a3a9835273a07375a182a1a471a051a341 box27686_27_gram1917_run0_eq (box27686_27_gram1917_run32_eq)

def box27686_27_gram1917 : Tree 12 := .close 46 0x86b996b898b696a5a983987395739571a341a62186219740914086b943a761a587a396a390a38193a9839873a2738273a653914363525371a341403132a0a9409740914043a7a67587a390a3a9835273a07375a182a1a471a051a341
private theorem box27686_27_gram1917_checked : box27686_27_gram1917.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1915_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1917_run (by decide +kernel)

def box27686_27_gram1915 : Tree 12 := .split 16 0x32a0a94090a3a9832173a073a34140313270a940637263715371437170313270 1 10 (146834082333351) box27686_27_gram1916 box27686_27_gram1917
private theorem box27686_27_gram1915_checked : box27686_27_gram1915.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1911_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1915_run box27686_27_gram1915_left_eq box27686_27_gram1915_right_eq box27686_27_gram1916_checked box27686_27_gram1917_checked

def box27686_27_gram1911 : Tree 12 := .split 19 0x984084a787a380a38493a073a051a3414031984084a78073507375a1a4716371437197317031 3 7 (38196065456498) box27686_27_gram1912 box27686_27_gram1915
private theorem box27686_27_gram1911_checked : box27686_27_gram1911.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1910_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1911_run box27686_27_gram1911_left_eq box27686_27_gram1911_right_eq box27686_27_gram1912_checked box27686_27_gram1915_checked

private def box27686_27_gram1918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1910_right.bind (run row27686Orientation.signs 16 0x43a787a38471a3414031984084a787a38073507387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_27_gram1918_run0 : Option (Grid 12) := box27686_27_gram1918_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1918_run0_eq : (box27686_27_gram1910_right.bind (run row27686Orientation.signs 16 0x43a787a38471a3414031984084a787a38073507387a175a1a471a37143717031)) = box27686_27_gram1918_run0 := by decide +kernel

private theorem box27686_27_gram1918_run : box27686_27_gram1910_right.bind (run row27686Orientation.signs 16 0x43a787a38471a3414031984084a787a38073507387a175a1a471a37143717031) = box27686_27_gram1918_run0 :=
  box27686_27_gram1918_run0_eq

private def box27686_27_gram1918_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1918_run0 0 0 3 7 (38196065456498) false).map Grid.toRows)
private def box27686_27_gram1918_left : Option (Grid 12) := box27686_27_gram1918_leftRows.map Grid.ofRows
private theorem box27686_27_gram1918_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1918_run0 0 0 3 7 (38196065456498) false = box27686_27_gram1918_left := by decide +kernel

private def box27686_27_gram1918_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1918_run0 0 0 3 7 (38196065456498) true).map Grid.toRows)
private def box27686_27_gram1918_right : Option (Grid 12) := box27686_27_gram1918_rightRows.map Grid.ofRows
private theorem box27686_27_gram1918_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1918_run0 0 0 3 7 (38196065456498) true = box27686_27_gram1918_right := by decide +kernel

private def box27686_27_gram1919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1918_left.bind (run row27686Orientation.signs 32 0x52969671762192a096b898b661a59873967195719731a621862176219740914086b961a587a390a3819398739671a3419731a6217621a9409740914061a590a382739143769282a14031a62192a0a940984043a761a587a392a390a38493a273527321738073a6536352a051a3419731503140313270a940984097405273a0739143904363725371437170313270))).map Grid.toRows)
private def box27686_27_gram1919_run0 : Option (Grid 12) := box27686_27_gram1919_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1919_run0_eq : (box27686_27_gram1918_left.bind (run row27686Orientation.signs 32 0x52969671762192a096b898b661a59873967195719731a621862176219740914086b961a587a390a3819398739671a3419731a6217621a9409740914061a590a382739143769282a14031a62192a0a940984043a761a587a392a390a38493a273527321738073a6536352a051a3419731503140313270a940984097405273a0739143904363725371437170313270)) = box27686_27_gram1919_run0 := by decide +kernel

private def box27686_27_gram1919_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1919_run0.bind (run row27686Orientation.signs 32 0x52969671762192a096b898b661a59873967195719731a621862176219740914086b961a587a390a3819398739671a3419731a6217621a9409740914061a590a382739143769282a14031a62192a0))).map Grid.toRows)
private def box27686_27_gram1919_run32 : Option (Grid 12) := box27686_27_gram1919_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1919_run32_eq : (box27686_27_gram1919_run0.bind (run row27686Orientation.signs 32 0x52969671762192a096b898b661a59873967195719731a621862176219740914086b961a587a390a3819398739671a3419731a6217621a9409740914061a590a382739143769282a14031a62192a0)) = box27686_27_gram1919_run32 := by decide +kernel

private def box27686_27_gram1919_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1919_run32.bind (run row27686Orientation.signs 7 0x52969671762192a096b898b661a5))).map Grid.toRows)
private def box27686_27_gram1919_run64 : Option (Grid 12) := box27686_27_gram1919_run64Rows.map Grid.ofRows
private theorem box27686_27_gram1919_run64_eq : (box27686_27_gram1919_run32.bind (run row27686Orientation.signs 7 0x52969671762192a096b898b661a5)) = box27686_27_gram1919_run64 := by decide +kernel

private theorem box27686_27_gram1919_run : box27686_27_gram1918_left.bind (run row27686Orientation.signs 71 0x52969671762192a096b898b661a59873967195719731a621862176219740914086b961a587a390a3819398739671a3419731a6217621a9409740914061a590a382739143769282a14031a62192a0a940984043a761a587a392a390a38493a273527321738073a6536352a051a3419731503140313270a940984097405273a0739143904363725371437170313270) = box27686_27_gram1919_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x52969671762192a096b898b661a59873967195719731a621862176219740914086b961a587a390a3819398739671a3419731a6217621a9409740914061a590a382739143769282a14031a62192a0a940984043a761a587a392a390a38493a273527321738073a6536352a051a3419731503140313270a940984097405273a0739143904363725371437170313270 box27686_27_gram1919_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x52969671762192a096b898b661a59873967195719731a621862176219740914086b961a587a390a3819398739671a3419731a6217621a9409740914061a590a382739143769282a14031a62192a0 box27686_27_gram1919_run32_eq (box27686_27_gram1919_run64_eq))

def box27686_27_gram1919 : Tree 12 := .close 71 0x52969671762192a096b898b661a59873967195719731a621862176219740914086b961a587a390a3819398739671a3419731a6217621a9409740914061a590a382739143769282a14031a62192a0a940984043a761a587a392a390a38493a273527321738073a6536352a051a3419731503140313270a940984097405273a0739143904363725371437170313270
private theorem box27686_27_gram1919_checked : box27686_27_gram1919.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1918_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1919_run (by decide +kernel)

private def box27686_27_gram1920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1918_right.bind (run row27686Orientation.signs 32 0x976276919671976197317621914096b898b661a592a398739143967197314031a62186217621a9409740914086b943a761a587a381939873a27382739671a34197319031a62176219740914061a587a3973190314031a62161a5914376a2a621914043a761a5a2732173a65390436352403192a03270a940984084935273a0738073904363725371437170313270))).map Grid.toRows)
private def box27686_27_gram1920_run0 : Option (Grid 12) := box27686_27_gram1920_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1920_run0_eq : (box27686_27_gram1918_right.bind (run row27686Orientation.signs 32 0x976276919671976197317621914096b898b661a592a398739143967197314031a62186217621a9409740914086b943a761a587a381939873a27382739671a34197319031a62176219740914061a587a3973190314031a62161a5914376a2a621914043a761a5a2732173a65390436352403192a03270a940984084935273a0738073904363725371437170313270)) = box27686_27_gram1920_run0 := by decide +kernel

private def box27686_27_gram1920_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1920_run0.bind (run row27686Orientation.signs 32 0x976276919671976197317621914096b898b661a592a398739143967197314031a62186217621a9409740914086b943a761a587a381939873a27382739671a34197319031a62176219740914061a5))).map Grid.toRows)
private def box27686_27_gram1920_run32 : Option (Grid 12) := box27686_27_gram1920_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1920_run32_eq : (box27686_27_gram1920_run0.bind (run row27686Orientation.signs 32 0x976276919671976197317621914096b898b661a592a398739143967197314031a62186217621a9409740914086b943a761a587a381939873a27382739671a34197319031a62176219740914061a5)) = box27686_27_gram1920_run32 := by decide +kernel

private def box27686_27_gram1920_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1920_run32.bind (run row27686Orientation.signs 7 0x9762769196719761973176219140))).map Grid.toRows)
private def box27686_27_gram1920_run64 : Option (Grid 12) := box27686_27_gram1920_run64Rows.map Grid.ofRows
private theorem box27686_27_gram1920_run64_eq : (box27686_27_gram1920_run32.bind (run row27686Orientation.signs 7 0x9762769196719761973176219140)) = box27686_27_gram1920_run64 := by decide +kernel

private theorem box27686_27_gram1920_run : box27686_27_gram1918_right.bind (run row27686Orientation.signs 71 0x976276919671976197317621914096b898b661a592a398739143967197314031a62186217621a9409740914086b943a761a587a381939873a27382739671a34197319031a62176219740914061a587a3973190314031a62161a5914376a2a621914043a761a5a2732173a65390436352403192a03270a940984084935273a0738073904363725371437170313270) = box27686_27_gram1920_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x976276919671976197317621914096b898b661a592a398739143967197314031a62186217621a9409740914086b943a761a587a381939873a27382739671a34197319031a62176219740914061a587a3973190314031a62161a5914376a2a621914043a761a5a2732173a65390436352403192a03270a940984084935273a0738073904363725371437170313270 box27686_27_gram1920_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x976276919671976197317621914096b898b661a592a398739143967197314031a62186217621a9409740914086b943a761a587a381939873a27382739671a34197319031a62176219740914061a5 box27686_27_gram1920_run32_eq (box27686_27_gram1920_run64_eq))

def box27686_27_gram1920 : Tree 12 := .close 71 0x976276919671976197317621914096b898b661a592a398739143967197314031a62186217621a9409740914086b943a761a587a381939873a27382739671a34197319031a62176219740914061a587a3973190314031a62161a5914376a2a621914043a761a5a2732173a65390436352403192a03270a940984084935273a0738073904363725371437170313270
private theorem box27686_27_gram1920_checked : box27686_27_gram1920.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1918_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1920_run (by decide +kernel)

def box27686_27_gram1918 : Tree 12 := .split 16 0x43a787a38471a3414031984084a787a38073507387a175a1a471a37143717031 3 7 (38196065456498) box27686_27_gram1919 box27686_27_gram1920
private theorem box27686_27_gram1918_checked : box27686_27_gram1918.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1910_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1918_run box27686_27_gram1918_left_eq box27686_27_gram1918_right_eq box27686_27_gram1919_checked box27686_27_gram1920_checked

def box27686_27_gram1910 : Tree 12 := .split 6 0x403143a787a3a34187a1a471 1 7 (-84162388267941) box27686_27_gram1911 box27686_27_gram1918
private theorem box27686_27_gram1910_checked : box27686_27_gram1910.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1909_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1910_run box27686_27_gram1910_left_eq box27686_27_gram1910_right_eq box27686_27_gram1911_checked box27686_27_gram1918_checked

private def box27686_27_gram1921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1909_right.bind (run row27686Orientation.signs 9 0x914387a1403143a787a3a34143a7a471a341))).map Grid.toRows)
private def box27686_27_gram1921_run0 : Option (Grid 12) := box27686_27_gram1921_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1921_run0_eq : (box27686_27_gram1909_right.bind (run row27686Orientation.signs 9 0x914387a1403143a787a3a34143a7a471a341)) = box27686_27_gram1921_run0 := by decide +kernel

private theorem box27686_27_gram1921_run : box27686_27_gram1909_right.bind (run row27686Orientation.signs 9 0x914387a1403143a787a3a34143a7a471a341) = box27686_27_gram1921_run0 :=
  box27686_27_gram1921_run0_eq

private def box27686_27_gram1921_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1921_run0 0 0 1 7 (-84162388267941) false).map Grid.toRows)
private def box27686_27_gram1921_left : Option (Grid 12) := box27686_27_gram1921_leftRows.map Grid.ofRows
private theorem box27686_27_gram1921_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1921_run0 0 0 1 7 (-84162388267941) false = box27686_27_gram1921_left := by decide +kernel

private def box27686_27_gram1921_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1921_run0 0 0 1 7 (-84162388267941) true).map Grid.toRows)
private def box27686_27_gram1921_right : Option (Grid 12) := box27686_27_gram1921_rightRows.map Grid.ofRows
private theorem box27686_27_gram1921_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1921_run0 0 0 1 7 (-84162388267941) true = box27686_27_gram1921_right := by decide +kernel

private def box27686_27_gram1922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1921_left.bind (run row27686Orientation.signs 30 0xa341403143a790a3a94090a3a051a34150314031a94043a790a3a0735371a051a341a940984084a743a7a675a0738073507375a1a471637197417031))).map Grid.toRows)
private def box27686_27_gram1922_run0 : Option (Grid 12) := box27686_27_gram1922_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1922_run0_eq : (box27686_27_gram1921_left.bind (run row27686Orientation.signs 30 0xa341403143a790a3a94090a3a051a34150314031a94043a790a3a0735371a051a341a940984084a743a7a675a0738073507375a1a471637197417031)) = box27686_27_gram1922_run0 := by decide +kernel

private theorem box27686_27_gram1922_run : box27686_27_gram1921_left.bind (run row27686Orientation.signs 30 0xa341403143a790a3a94090a3a051a34150314031a94043a790a3a0735371a051a341a940984084a743a7a675a0738073507375a1a471637197417031) = box27686_27_gram1922_run0 :=
  box27686_27_gram1922_run0_eq

private def box27686_27_gram1922_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1922_run0 0 0 3 7 (38196065456498) false).map Grid.toRows)
private def box27686_27_gram1922_left : Option (Grid 12) := box27686_27_gram1922_leftRows.map Grid.ofRows
private theorem box27686_27_gram1922_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1922_run0 0 0 3 7 (38196065456498) false = box27686_27_gram1922_left := by decide +kernel

private def box27686_27_gram1922_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1922_run0 0 0 3 7 (38196065456498) true).map Grid.toRows)
private def box27686_27_gram1922_right : Option (Grid 12) := box27686_27_gram1922_rightRows.map Grid.ofRows
private theorem box27686_27_gram1922_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1922_run0 0 0 3 7 (38196065456498) true = box27686_27_gram1922_right := by decide +kernel

private def box27686_27_gram1923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1922_left.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a5819398739671a621862176219740914086b961a587a390a3819398739673914376926352a3414031a62143a761a596a392a3a273827352732173a6539672635292a032a0a9409740914087a392a390a35273a07376a26372a3414031327043a7a27370313270))).map Grid.toRows)
private def box27686_27_gram1923_run0 : Option (Grid 12) := box27686_27_gram1923_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1923_run0_eq : (box27686_27_gram1922_left.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a5819398739671a621862176219740914086b961a587a390a3819398739673914376926352a3414031a62143a761a596a392a3a273827352732173a6539672635292a032a0a9409740914087a392a390a35273a07376a26372a3414031327043a7a27370313270)) = box27686_27_gram1923_run0 := by decide +kernel

private def box27686_27_gram1923_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1923_run0.bind (run row27686Orientation.signs 25 0x8691862186b996b898b661a5819398739671a621862176219740914086b961a587a390a3819398739673914376926352a341))).map Grid.toRows)
private def box27686_27_gram1923_run32 : Option (Grid 12) := box27686_27_gram1923_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1923_run32_eq : (box27686_27_gram1923_run0.bind (run row27686Orientation.signs 25 0x8691862186b996b898b661a5819398739671a621862176219740914086b961a587a390a3819398739673914376926352a341)) = box27686_27_gram1923_run32 := by decide +kernel

private theorem box27686_27_gram1923_run : box27686_27_gram1922_left.bind (run row27686Orientation.signs 57 0x8691862186b996b898b661a5819398739671a621862176219740914086b961a587a390a3819398739673914376926352a3414031a62143a761a596a392a3a273827352732173a6539672635292a032a0a9409740914087a392a390a35273a07376a26372a3414031327043a7a27370313270) = box27686_27_gram1923_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x8691862186b996b898b661a5819398739671a621862176219740914086b961a587a390a3819398739673914376926352a3414031a62143a761a596a392a3a273827352732173a6539672635292a032a0a9409740914087a392a390a35273a07376a26372a3414031327043a7a27370313270 box27686_27_gram1923_run0_eq (box27686_27_gram1923_run32_eq)

def box27686_27_gram1923 : Tree 12 := .close 57 0x8691862186b996b898b661a5819398739671a621862176219740914086b961a587a390a3819398739673914376926352a3414031a62143a761a596a392a3a273827352732173a6539672635292a032a0a9409740914087a392a390a35273a07376a26372a3414031327043a7a27370313270
private theorem box27686_27_gram1923_checked : box27686_27_gram1923.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1922_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1923_run (by decide +kernel)

private def box27686_27_gram1924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1922_right.bind (run row27686Orientation.signs 32 0x87628732763286917691976182618621762186b963a996b898b661a5819398739671a62186217621a9409740914086b961a590a3819398739673a27382739143769263524031a62192a032a0a9409740914043a761a587a396a392a390a3a2735273a073a65396726352a341403132a0a94043a792a390a352732173a07376a26372a341403132a03270a940974043a7a273a0736371537170313270))).map Grid.toRows)
private def box27686_27_gram1924_run0 : Option (Grid 12) := box27686_27_gram1924_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1924_run0_eq : (box27686_27_gram1922_right.bind (run row27686Orientation.signs 32 0x87628732763286917691976182618621762186b963a996b898b661a5819398739671a62186217621a9409740914086b961a590a3819398739673a27382739143769263524031a62192a032a0a9409740914043a761a587a396a392a390a3a2735273a073a65396726352a341403132a0a94043a792a390a352732173a07376a26372a341403132a03270a940974043a7a273a0736371537170313270)) = box27686_27_gram1924_run0 := by decide +kernel

private def box27686_27_gram1924_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1924_run0.bind (run row27686Orientation.signs 32 0x87628732763286917691976182618621762186b963a996b898b661a5819398739671a62186217621a9409740914086b961a590a3819398739673a27382739143769263524031a62192a032a0a9409740914043a761a587a396a392a3))).map Grid.toRows)
private def box27686_27_gram1924_run32 : Option (Grid 12) := box27686_27_gram1924_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1924_run32_eq : (box27686_27_gram1924_run0.bind (run row27686Orientation.signs 32 0x87628732763286917691976182618621762186b963a996b898b661a5819398739671a62186217621a9409740914086b961a590a3819398739673a27382739143769263524031a62192a032a0a9409740914043a761a587a396a392a3)) = box27686_27_gram1924_run32 := by decide +kernel

private def box27686_27_gram1924_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1924_run32.bind (run row27686Orientation.signs 14 0x87628732763286917691976182618621762186b963a996b898b661a5))).map Grid.toRows)
private def box27686_27_gram1924_run64 : Option (Grid 12) := box27686_27_gram1924_run64Rows.map Grid.ofRows
private theorem box27686_27_gram1924_run64_eq : (box27686_27_gram1924_run32.bind (run row27686Orientation.signs 14 0x87628732763286917691976182618621762186b963a996b898b661a5)) = box27686_27_gram1924_run64 := by decide +kernel

private theorem box27686_27_gram1924_run : box27686_27_gram1922_right.bind (run row27686Orientation.signs 78 0x87628732763286917691976182618621762186b963a996b898b661a5819398739671a62186217621a9409740914086b961a590a3819398739673a27382739143769263524031a62192a032a0a9409740914043a761a587a396a392a390a3a2735273a073a65396726352a341403132a0a94043a792a390a352732173a07376a26372a341403132a03270a940974043a7a273a0736371537170313270) = box27686_27_gram1924_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x87628732763286917691976182618621762186b963a996b898b661a5819398739671a62186217621a9409740914086b961a590a3819398739673a27382739143769263524031a62192a032a0a9409740914043a761a587a396a392a390a3a2735273a073a65396726352a341403132a0a94043a792a390a352732173a07376a26372a341403132a03270a940974043a7a273a0736371537170313270 box27686_27_gram1924_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x87628732763286917691976182618621762186b963a996b898b661a5819398739671a62186217621a9409740914086b961a590a3819398739673a27382739143769263524031a62192a032a0a9409740914043a761a587a396a392a3 box27686_27_gram1924_run32_eq (box27686_27_gram1924_run64_eq))

def box27686_27_gram1924 : Tree 12 := .close 78 0x87628732763286917691976182618621762186b963a996b898b661a5819398739671a62186217621a9409740914086b961a590a3819398739673a27382739143769263524031a62192a032a0a9409740914043a761a587a396a392a390a3a2735273a073a65396726352a341403132a0a94043a792a390a352732173a07376a26372a341403132a03270a940974043a7a273a0736371537170313270
private theorem box27686_27_gram1924_checked : box27686_27_gram1924.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1922_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1924_run (by decide +kernel)

def box27686_27_gram1922 : Tree 12 := .split 30 0xa341403143a790a3a94090a3a051a34150314031a94043a790a3a0735371a051a341a940984084a743a7a675a0738073507375a1a471637197417031 3 7 (38196065456498) box27686_27_gram1923 box27686_27_gram1924
private theorem box27686_27_gram1922_checked : box27686_27_gram1922.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1921_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1922_run box27686_27_gram1922_left_eq box27686_27_gram1922_right_eq box27686_27_gram1923_checked box27686_27_gram1924_checked

private def box27686_27_gram1925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1921_right.bind (run row27686Orientation.signs 17 0xa940a341403143a790a3a051a341a940984084a743a7a0738073507375a1a4717031))).map Grid.toRows)
private def box27686_27_gram1925_run0 : Option (Grid 12) := box27686_27_gram1925_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1925_run0_eq : (box27686_27_gram1921_right.bind (run row27686Orientation.signs 17 0xa940a341403143a790a3a051a341a940984084a743a7a0738073507375a1a4717031)) = box27686_27_gram1925_run0 := by decide +kernel

private theorem box27686_27_gram1925_run : box27686_27_gram1921_right.bind (run row27686Orientation.signs 17 0xa940a341403143a790a3a051a341a940984084a743a7a0738073507375a1a4717031) = box27686_27_gram1925_run0 :=
  box27686_27_gram1925_run0_eq

private def box27686_27_gram1925_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1925_run0 0 0 3 7 (38196065456498) false).map Grid.toRows)
private def box27686_27_gram1925_left : Option (Grid 12) := box27686_27_gram1925_leftRows.map Grid.ofRows
private theorem box27686_27_gram1925_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1925_run0 0 0 3 7 (38196065456498) false = box27686_27_gram1925_left := by decide +kernel

private def box27686_27_gram1925_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1925_run0 0 0 3 7 (38196065456498) true).map Grid.toRows)
private def box27686_27_gram1925_right : Option (Grid 12) := box27686_27_gram1925_rightRows.map Grid.ofRows
private theorem box27686_27_gram1925_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1925_run0 0 0 3 7 (38196065456498) true = box27686_27_gram1925_right := by decide +kernel

private def box27686_27_gram1926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1925_left.bind (run row27686Orientation.signs 32 0x96b898b6987396719731862176219740914086b961a587a390a38193987382739671a34197314031a621762161a5a67587a3a2732173a65391437692635292a03270a9409740914043a792a3a2735273a07363725371973170313270))).map Grid.toRows)
private def box27686_27_gram1926_run0 : Option (Grid 12) := box27686_27_gram1926_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1926_run0_eq : (box27686_27_gram1925_left.bind (run row27686Orientation.signs 32 0x96b898b6987396719731862176219740914086b961a587a390a38193987382739671a34197314031a621762161a5a67587a3a2732173a65391437692635292a03270a9409740914043a792a3a2735273a07363725371973170313270)) = box27686_27_gram1926_run0 := by decide +kernel

private def box27686_27_gram1926_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1926_run0.bind (run row27686Orientation.signs 14 0x96b898b6987396719731862176219740914086b961a587a390a38193))).map Grid.toRows)
private def box27686_27_gram1926_run32 : Option (Grid 12) := box27686_27_gram1926_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1926_run32_eq : (box27686_27_gram1926_run0.bind (run row27686Orientation.signs 14 0x96b898b6987396719731862176219740914086b961a587a390a38193)) = box27686_27_gram1926_run32 := by decide +kernel

private theorem box27686_27_gram1926_run : box27686_27_gram1925_left.bind (run row27686Orientation.signs 46 0x96b898b6987396719731862176219740914086b961a587a390a38193987382739671a34197314031a621762161a5a67587a3a2732173a65391437692635292a03270a9409740914043a792a3a2735273a07363725371973170313270) = box27686_27_gram1926_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x96b898b6987396719731862176219740914086b961a587a390a38193987382739671a34197314031a621762161a5a67587a3a2732173a65391437692635292a03270a9409740914043a792a3a2735273a07363725371973170313270 box27686_27_gram1926_run0_eq (box27686_27_gram1926_run32_eq)

def box27686_27_gram1926 : Tree 12 := .close 46 0x96b898b6987396719731862176219740914086b961a587a390a38193987382739671a34197314031a621762161a5a67587a3a2732173a65391437692635292a03270a9409740914043a792a3a2735273a07363725371973170313270
private theorem box27686_27_gram1926_checked : box27686_27_gram1926.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1925_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1926_run (by decide +kernel)

private def box27686_27_gram1927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1925_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762186b961a5819398739671a62176219740914061a5a27382732173a6539143769296726352403192a03270a940974043a797a387a392a390a3a2735273a0736372537170313270))).map Grid.toRows)
private def box27686_27_gram1927_run0 : Option (Grid 12) := box27686_27_gram1927_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1927_run0_eq : (box27686_27_gram1925_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762186b961a5819398739671a62176219740914061a5a27382732173a6539143769296726352403192a03270a940974043a797a387a392a390a3a2735273a0736372537170313270)) = box27686_27_gram1927_run0 := by decide +kernel

private def box27686_27_gram1927_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1927_run0.bind (run row27686Orientation.signs 9 0x86b996b898b696718621762186b961a58193))).map Grid.toRows)
private def box27686_27_gram1927_run32 : Option (Grid 12) := box27686_27_gram1927_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1927_run32_eq : (box27686_27_gram1927_run0.bind (run row27686Orientation.signs 9 0x86b996b898b696718621762186b961a58193)) = box27686_27_gram1927_run32 := by decide +kernel

private theorem box27686_27_gram1927_run : box27686_27_gram1925_right.bind (run row27686Orientation.signs 41 0x86b996b898b696718621762186b961a5819398739671a62176219740914061a5a27382732173a6539143769296726352403192a03270a940974043a797a387a392a390a3a2735273a0736372537170313270) = box27686_27_gram1927_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x86b996b898b696718621762186b961a5819398739671a62176219740914061a5a27382732173a6539143769296726352403192a03270a940974043a797a387a392a390a3a2735273a0736372537170313270 box27686_27_gram1927_run0_eq (box27686_27_gram1927_run32_eq)

def box27686_27_gram1927 : Tree 12 := .close 41 0x86b996b898b696718621762186b961a5819398739671a62176219740914061a5a27382732173a6539143769296726352403192a03270a940974043a797a387a392a390a3a2735273a0736372537170313270
private theorem box27686_27_gram1927_checked : box27686_27_gram1927.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1925_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1927_run (by decide +kernel)

def box27686_27_gram1925 : Tree 12 := .split 17 0xa940a341403143a790a3a051a341a940984084a743a7a0738073507375a1a4717031 3 7 (38196065456498) box27686_27_gram1926 box27686_27_gram1927
private theorem box27686_27_gram1925_checked : box27686_27_gram1925.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1921_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1925_run box27686_27_gram1925_left_eq box27686_27_gram1925_right_eq box27686_27_gram1926_checked box27686_27_gram1927_checked

def box27686_27_gram1921 : Tree 12 := .split 9 0x914387a1403143a787a3a34143a7a471a341 1 7 (-84162388267941) box27686_27_gram1922 box27686_27_gram1925
private theorem box27686_27_gram1921_checked : box27686_27_gram1921.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1909_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1921_run box27686_27_gram1921_left_eq box27686_27_gram1921_right_eq box27686_27_gram1922_checked box27686_27_gram1925_checked

def box27686_27_gram1909 : Tree 12 := .split 0 0x0 1 10 (152481891742644) box27686_27_gram1910 box27686_27_gram1921
theorem box27686_27_gram1909_checked : box27686_27_gram1909.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1893_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1909_run box27686_27_gram1909_left_eq box27686_27_gram1909_right_eq box27686_27_gram1910_checked box27686_27_gram1921_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
