module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_26_gram1821_run : box27686_26_gram1807_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1807_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1807_right

private def box27686_26_gram1821_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1807_right 0 0 1 10 (152183712950925) false).map Grid.toRows)
private def box27686_26_gram1821_left : Option (Grid 12) := box27686_26_gram1821_leftRows.map Grid.ofRows
private theorem box27686_26_gram1821_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1807_right 0 0 1 10 (152183712950925) false = box27686_26_gram1821_left := by decide +kernel

private def box27686_26_gram1821_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1807_right 0 0 1 10 (152183712950925) true).map Grid.toRows)
private def box27686_26_gram1821_right : Option (Grid 12) := box27686_26_gram1821_rightRows.map Grid.ofRows
private theorem box27686_26_gram1821_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1807_right 0 0 1 10 (152183712950925) true = box27686_26_gram1821_right := by decide +kernel

private def box27686_26_gram1822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1821_left.bind (run row27686Orientation.signs 6 0x403143a787a3a34187a1a471))).map Grid.toRows)
private def box27686_26_gram1822_run0 : Option (Grid 12) := box27686_26_gram1822_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1822_run0_eq : (box27686_26_gram1821_left.bind (run row27686Orientation.signs 6 0x403143a787a3a34187a1a471)) = box27686_26_gram1822_run0 := by decide +kernel

private theorem box27686_26_gram1822_run : box27686_26_gram1821_left.bind (run row27686Orientation.signs 6 0x403143a787a3a34187a1a471) = box27686_26_gram1822_run0 :=
  box27686_26_gram1822_run0_eq

private def box27686_26_gram1822_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1822_run0 0 0 1 7 (-84002507784966) false).map Grid.toRows)
private def box27686_26_gram1822_left : Option (Grid 12) := box27686_26_gram1822_leftRows.map Grid.ofRows
private theorem box27686_26_gram1822_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1822_run0 0 0 1 7 (-84002507784966) false = box27686_26_gram1822_left := by decide +kernel

private def box27686_26_gram1822_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1822_run0 0 0 1 7 (-84002507784966) true).map Grid.toRows)
private def box27686_26_gram1822_right : Option (Grid 12) := box27686_26_gram1822_rightRows.map Grid.ofRows
private theorem box27686_26_gram1822_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1822_run0 0 0 1 7 (-84002507784966) true = box27686_26_gram1822_right := by decide +kernel

private def box27686_26_gram1823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1822_left.bind (run row27686Orientation.signs 19 0x984084a787a380a38493a073a051a3414031984084a78073507375a1a4716371437197317031))).map Grid.toRows)
private def box27686_26_gram1823_run0 : Option (Grid 12) := box27686_26_gram1823_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1823_run0_eq : (box27686_26_gram1822_left.bind (run row27686Orientation.signs 19 0x984084a787a380a38493a073a051a3414031984084a78073507375a1a4716371437197317031)) = box27686_26_gram1823_run0 := by decide +kernel

private theorem box27686_26_gram1823_run : box27686_26_gram1822_left.bind (run row27686Orientation.signs 19 0x984084a787a380a38493a073a051a3414031984084a78073507375a1a4716371437197317031) = box27686_26_gram1823_run0 :=
  box27686_26_gram1823_run0_eq

private def box27686_26_gram1823_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1823_run0 0 0 3 7 (37794724737578) false).map Grid.toRows)
private def box27686_26_gram1823_left : Option (Grid 12) := box27686_26_gram1823_leftRows.map Grid.ofRows
private theorem box27686_26_gram1823_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1823_run0 0 0 3 7 (37794724737578) false = box27686_26_gram1823_left := by decide +kernel

private def box27686_26_gram1823_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1823_run0 0 0 3 7 (37794724737578) true).map Grid.toRows)
private def box27686_26_gram1823_right : Option (Grid 12) := box27686_26_gram1823_rightRows.map Grid.ofRows
private theorem box27686_26_gram1823_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1823_run0 0 0 3 7 (37794724737578) true = box27686_26_gram1823_right := by decide +kernel

private def box27686_26_gram1824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1823_left.bind (run row27686Orientation.signs 8 0x40313270a94063725371437170313270))).map Grid.toRows)
private def box27686_26_gram1824_run0 : Option (Grid 12) := box27686_26_gram1824_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1824_run0_eq : (box27686_26_gram1823_left.bind (run row27686Orientation.signs 8 0x40313270a94063725371437170313270)) = box27686_26_gram1824_run0 := by decide +kernel

private theorem box27686_26_gram1824_run : box27686_26_gram1823_left.bind (run row27686Orientation.signs 8 0x40313270a94063725371437170313270) = box27686_26_gram1824_run0 :=
  box27686_26_gram1824_run0_eq

private def box27686_26_gram1824_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1824_run0 0 0 1 10 (146524557457807) false).map Grid.toRows)
private def box27686_26_gram1824_left : Option (Grid 12) := box27686_26_gram1824_leftRows.map Grid.ofRows
private theorem box27686_26_gram1824_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1824_run0 0 0 1 10 (146524557457807) false = box27686_26_gram1824_left := by decide +kernel

private def box27686_26_gram1824_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1824_run0 0 0 1 10 (146524557457807) true).map Grid.toRows)
private def box27686_26_gram1824_right : Option (Grid 12) := box27686_26_gram1824_rightRows.map Grid.ofRows
private theorem box27686_26_gram1824_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1824_run0 0 0 1 10 (146524557457807) true = box27686_26_gram1824_right := by decide +kernel

private def box27686_26_gram1825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1824_left.bind (run row27686Orientation.signs 26 0x52b6b2a3ba83b5735273b792b398b79498a397a392a3a9839873a273a34192a0a940974087a390a3a983a07375a1a471a051a341))).map Grid.toRows)
private def box27686_26_gram1825_run0 : Option (Grid 12) := box27686_26_gram1825_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1825_run0_eq : (box27686_26_gram1824_left.bind (run row27686Orientation.signs 26 0x52b6b2a3ba83b5735273b792b398b79498a397a392a3a9839873a273a34192a0a940974087a390a3a983a07375a1a471a051a341)) = box27686_26_gram1825_run0 := by decide +kernel

private theorem box27686_26_gram1825_run : box27686_26_gram1824_left.bind (run row27686Orientation.signs 26 0x52b6b2a3ba83b5735273b792b398b79498a397a392a3a9839873a273a34192a0a940974087a390a3a983a07375a1a471a051a341) = box27686_26_gram1825_run0 :=
  box27686_26_gram1825_run0_eq

def box27686_26_gram1825 : Tree 12 := .close 26 0x52b6b2a3ba83b5735273b792b398b79498a397a392a3a9839873a273a34192a0a940974087a390a3a983a07375a1a471a051a341
private theorem box27686_26_gram1825_checked : box27686_26_gram1825.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1824_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1825_run (by decide +kernel)

private def box27686_26_gram1826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1824_right.bind (run row27686Orientation.signs 32 0x736276919761762163a996b861a597a3a983987391437692a341a6218621a9409740914086b943a761a587a396a390a38193a9839873a27382732173a073a6539143967263525371a341403192a032a0a9409740914043a7a67587a392a390a3a983a2735273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_26_gram1826_run0 : Option (Grid 12) := box27686_26_gram1826_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1826_run0_eq : (box27686_26_gram1824_right.bind (run row27686Orientation.signs 32 0x736276919761762163a996b861a597a3a983987391437692a341a6218621a9409740914086b943a761a587a396a390a38193a9839873a27382732173a073a6539143967263525371a341403192a032a0a9409740914043a7a67587a392a390a3a983a2735273a07375a1a471a051a341)) = box27686_26_gram1826_run0 := by decide +kernel

private def box27686_26_gram1826_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1826_run0.bind (run row27686Orientation.signs 24 0x736276919761762163a996b861a597a3a983987391437692a341a6218621a9409740914086b943a761a587a396a390a3))).map Grid.toRows)
private def box27686_26_gram1826_run32 : Option (Grid 12) := box27686_26_gram1826_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1826_run32_eq : (box27686_26_gram1826_run0.bind (run row27686Orientation.signs 24 0x736276919761762163a996b861a597a3a983987391437692a341a6218621a9409740914086b943a761a587a396a390a3)) = box27686_26_gram1826_run32 := by decide +kernel

private theorem box27686_26_gram1826_run : box27686_26_gram1824_right.bind (run row27686Orientation.signs 56 0x736276919761762163a996b861a597a3a983987391437692a341a6218621a9409740914086b943a761a587a396a390a38193a9839873a27382732173a073a6539143967263525371a341403192a032a0a9409740914043a7a67587a392a390a3a983a2735273a07375a1a471a051a341) = box27686_26_gram1826_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x736276919761762163a996b861a597a3a983987391437692a341a6218621a9409740914086b943a761a587a396a390a38193a9839873a27382732173a073a6539143967263525371a341403192a032a0a9409740914043a7a67587a392a390a3a983a2735273a07375a1a471a051a341 box27686_26_gram1826_run0_eq (box27686_26_gram1826_run32_eq)

def box27686_26_gram1826 : Tree 12 := .close 56 0x736276919761762163a996b861a597a3a983987391437692a341a6218621a9409740914086b943a761a587a396a390a38193a9839873a27382732173a073a6539143967263525371a341403192a032a0a9409740914043a7a67587a392a390a3a983a2735273a07375a1a471a051a341
private theorem box27686_26_gram1826_checked : box27686_26_gram1826.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1824_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1826_run (by decide +kernel)

def box27686_26_gram1824 : Tree 12 := .split 8 0x40313270a94063725371437170313270 1 10 (146524557457807) box27686_26_gram1825 box27686_26_gram1826
private theorem box27686_26_gram1824_checked : box27686_26_gram1824.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1823_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1824_run box27686_26_gram1824_left_eq box27686_26_gram1824_right_eq box27686_26_gram1825_checked box27686_26_gram1826_checked

private def box27686_26_gram1827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1823_right.bind (run row27686Orientation.signs 21 0x987332a0a940974087a390a3a9832173a073a34140313270a940a0739143637263715371437170313270))).map Grid.toRows)
private def box27686_26_gram1827_run0 : Option (Grid 12) := box27686_26_gram1827_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1827_run0_eq : (box27686_26_gram1823_right.bind (run row27686Orientation.signs 21 0x987332a0a940974087a390a3a9832173a073a34140313270a940a0739143637263715371437170313270)) = box27686_26_gram1827_run0 := by decide +kernel

private theorem box27686_26_gram1827_run : box27686_26_gram1823_right.bind (run row27686Orientation.signs 21 0x987332a0a940974087a390a3a9832173a073a34140313270a940a0739143637263715371437170313270) = box27686_26_gram1827_run0 :=
  box27686_26_gram1827_run0_eq

private def box27686_26_gram1827_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1827_run0 0 0 1 10 (146524557457807) false).map Grid.toRows)
private def box27686_26_gram1827_left : Option (Grid 12) := box27686_26_gram1827_leftRows.map Grid.ofRows
private theorem box27686_26_gram1827_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1827_run0 0 0 1 10 (146524557457807) false = box27686_26_gram1827_left := by decide +kernel

private def box27686_26_gram1827_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1827_run0 0 0 1 10 (146524557457807) true).map Grid.toRows)
private def box27686_26_gram1827_right : Option (Grid 12) := box27686_26_gram1827_rightRows.map Grid.ofRows
private theorem box27686_26_gram1827_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1827_run0 0 0 1 10 (146524557457807) true = box27686_26_gram1827_right := by decide +kernel

private def box27686_26_gram1828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1827_left.bind (run row27686Orientation.signs 32 0x216552736182826132a086b961a598a396a382a38193a9839873a2738273a073a65363525371a34132a0a94097409140a67587a390a3a9835273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_26_gram1828_run0 : Option (Grid 12) := box27686_26_gram1828_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1828_run0_eq : (box27686_26_gram1827_left.bind (run row27686Orientation.signs 32 0x216552736182826132a086b961a598a396a382a38193a9839873a2738273a073a65363525371a34132a0a94097409140a67587a390a3a9835273a07375a1a471a051a341)) = box27686_26_gram1828_run0 := by decide +kernel

private def box27686_26_gram1828_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1828_run0.bind (run row27686Orientation.signs 2 0x21655273))).map Grid.toRows)
private def box27686_26_gram1828_run32 : Option (Grid 12) := box27686_26_gram1828_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1828_run32_eq : (box27686_26_gram1828_run0.bind (run row27686Orientation.signs 2 0x21655273)) = box27686_26_gram1828_run32 := by decide +kernel

private theorem box27686_26_gram1828_run : box27686_26_gram1827_left.bind (run row27686Orientation.signs 34 0x216552736182826132a086b961a598a396a382a38193a9839873a2738273a073a65363525371a34132a0a94097409140a67587a390a3a9835273a07375a1a471a051a341) = box27686_26_gram1828_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x216552736182826132a086b961a598a396a382a38193a9839873a2738273a073a65363525371a34132a0a94097409140a67587a390a3a9835273a07375a1a471a051a341 box27686_26_gram1828_run0_eq (box27686_26_gram1828_run32_eq)

def box27686_26_gram1828 : Tree 12 := .close 34 0x216552736182826132a086b961a598a396a382a38193a9839873a2738273a073a65363525371a34132a0a94097409140a67587a390a3a9835273a07375a1a471a051a341
private theorem box27686_26_gram1828_checked : box27686_26_gram1828.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1827_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1828_run (by decide +kernel)

private def box27686_26_gram1829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1827_right.bind (run row27686Orientation.signs 32 0x96b898b696a5987395739571a62186219740914086b961a587a396a390a38193a9839873a2738273a653914363525371a341403132a0a94043a7a67587a35273a07375a182a1a471a341))).map Grid.toRows)
private def box27686_26_gram1829_run0 : Option (Grid 12) := box27686_26_gram1829_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1829_run0_eq : (box27686_26_gram1827_right.bind (run row27686Orientation.signs 32 0x96b898b696a5987395739571a62186219740914086b961a587a396a390a38193a9839873a2738273a653914363525371a341403132a0a94043a7a67587a35273a07375a182a1a471a341)) = box27686_26_gram1829_run0 := by decide +kernel

private def box27686_26_gram1829_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1829_run0.bind (run row27686Orientation.signs 5 0x96b898b696a598739573))).map Grid.toRows)
private def box27686_26_gram1829_run32 : Option (Grid 12) := box27686_26_gram1829_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1829_run32_eq : (box27686_26_gram1829_run0.bind (run row27686Orientation.signs 5 0x96b898b696a598739573)) = box27686_26_gram1829_run32 := by decide +kernel

private theorem box27686_26_gram1829_run : box27686_26_gram1827_right.bind (run row27686Orientation.signs 37 0x96b898b696a5987395739571a62186219740914086b961a587a396a390a38193a9839873a2738273a653914363525371a341403132a0a94043a7a67587a35273a07375a182a1a471a341) = box27686_26_gram1829_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x96b898b696a5987395739571a62186219740914086b961a587a396a390a38193a9839873a2738273a653914363525371a341403132a0a94043a7a67587a35273a07375a182a1a471a341 box27686_26_gram1829_run0_eq (box27686_26_gram1829_run32_eq)

def box27686_26_gram1829 : Tree 12 := .close 37 0x96b898b696a5987395739571a62186219740914086b961a587a396a390a38193a9839873a2738273a653914363525371a341403132a0a94043a7a67587a35273a07375a182a1a471a341
private theorem box27686_26_gram1829_checked : box27686_26_gram1829.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1827_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1829_run (by decide +kernel)

def box27686_26_gram1827 : Tree 12 := .split 21 0x987332a0a940974087a390a3a9832173a073a34140313270a940a0739143637263715371437170313270 1 10 (146524557457807) box27686_26_gram1828 box27686_26_gram1829
private theorem box27686_26_gram1827_checked : box27686_26_gram1827.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1823_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1827_run box27686_26_gram1827_left_eq box27686_26_gram1827_right_eq box27686_26_gram1828_checked box27686_26_gram1829_checked

def box27686_26_gram1823 : Tree 12 := .split 19 0x984084a787a380a38493a073a051a3414031984084a78073507375a1a4716371437197317031 3 7 (37794724737578) box27686_26_gram1824 box27686_26_gram1827
private theorem box27686_26_gram1823_checked : box27686_26_gram1823.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1822_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1823_run box27686_26_gram1823_left_eq box27686_26_gram1823_right_eq box27686_26_gram1824_checked box27686_26_gram1827_checked

private def box27686_26_gram1830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1822_right.bind (run row27686Orientation.signs 19 0x8471a9409840a051a3415031403184a787a3a0738073507387a175a1a471a371537143717031))).map Grid.toRows)
private def box27686_26_gram1830_run0 : Option (Grid 12) := box27686_26_gram1830_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1830_run0_eq : (box27686_26_gram1822_right.bind (run row27686Orientation.signs 19 0x8471a9409840a051a3415031403184a787a3a0738073507387a175a1a471a371537143717031)) = box27686_26_gram1830_run0 := by decide +kernel

private theorem box27686_26_gram1830_run : box27686_26_gram1822_right.bind (run row27686Orientation.signs 19 0x8471a9409840a051a3415031403184a787a3a0738073507387a175a1a471a371537143717031) = box27686_26_gram1830_run0 :=
  box27686_26_gram1830_run0_eq

private def box27686_26_gram1830_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1830_run0 0 0 3 7 (37794724737578) false).map Grid.toRows)
private def box27686_26_gram1830_left : Option (Grid 12) := box27686_26_gram1830_leftRows.map Grid.ofRows
private theorem box27686_26_gram1830_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1830_run0 0 0 3 7 (37794724737578) false = box27686_26_gram1830_left := by decide +kernel

private def box27686_26_gram1830_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1830_run0 0 0 3 7 (37794724737578) true).map Grid.toRows)
private def box27686_26_gram1830_right : Option (Grid 12) := box27686_26_gram1830_rightRows.map Grid.ofRows
private theorem box27686_26_gram1830_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1830_run0 0 0 3 7 (37794724737578) true = box27686_26_gram1830_right := by decide +kernel

private def box27686_26_gram1831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1830_left.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a596719731a62186217621914086b961a590a38193987396719731a6217621a9409740914061a590a382739143769282a197314031a62192a0a9409840974043a761a587a392a390a38493a27321738073a6536352a3413270a94087a390a35273a073914363725371437170313270))).map Grid.toRows)
private def box27686_26_gram1831_run0 : Option (Grid 12) := box27686_26_gram1831_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1831_run0_eq : (box27686_26_gram1830_left.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a596719731a62186217621914086b961a590a38193987396719731a6217621a9409740914061a590a382739143769282a197314031a62192a0a9409840974043a761a587a392a390a38493a27321738073a6536352a3413270a94087a390a35273a073914363725371437170313270)) = box27686_26_gram1831_run0 := by decide +kernel

private def box27686_26_gram1831_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1831_run0.bind (run row27686Orientation.signs 29 0x8691862186b996b898b661a596719731a62186217621914086b961a590a38193987396719731a6217621a9409740914061a590a3827391437692))).map Grid.toRows)
private def box27686_26_gram1831_run32 : Option (Grid 12) := box27686_26_gram1831_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1831_run32_eq : (box27686_26_gram1831_run0.bind (run row27686Orientation.signs 29 0x8691862186b996b898b661a596719731a62186217621914086b961a590a38193987396719731a6217621a9409740914061a590a3827391437692)) = box27686_26_gram1831_run32 := by decide +kernel

private theorem box27686_26_gram1831_run : box27686_26_gram1830_left.bind (run row27686Orientation.signs 61 0x8691862186b996b898b661a596719731a62186217621914086b961a590a38193987396719731a6217621a9409740914061a590a382739143769282a197314031a62192a0a9409840974043a761a587a392a390a38493a27321738073a6536352a3413270a94087a390a35273a073914363725371437170313270) = box27686_26_gram1831_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x8691862186b996b898b661a596719731a62186217621914086b961a590a38193987396719731a6217621a9409740914061a590a382739143769282a197314031a62192a0a9409840974043a761a587a392a390a38493a27321738073a6536352a3413270a94087a390a35273a073914363725371437170313270 box27686_26_gram1831_run0_eq (box27686_26_gram1831_run32_eq)

def box27686_26_gram1831 : Tree 12 := .close 61 0x8691862186b996b898b661a596719731a62186217621914086b961a590a38193987396719731a6217621a9409740914061a590a382739143769282a197314031a62192a0a9409840974043a761a587a392a390a38493a27321738073a6536352a3413270a94087a390a35273a073914363725371437170313270
private theorem box27686_26_gram1831_checked : box27686_26_gram1831.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1830_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1831_run (by decide +kernel)

private def box27686_26_gram1832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1830_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b898b661a59671a6218621762186b961a5819398739671a62176219740914061a587a3914376a282a1973190314031a621914043a761a5a27382732173a653914390436352a34140313270984043a787a390a38493527380736372a3715371437170313270))).map Grid.toRows)
private def box27686_26_gram1832_run0 : Option (Grid 12) := box27686_26_gram1832_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1832_run0_eq : (box27686_26_gram1830_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b898b661a59671a6218621762186b961a5819398739671a62176219740914061a587a3914376a282a1973190314031a621914043a761a5a27382732173a653914390436352a34140313270984043a787a390a38493527380736372a3715371437170313270)) = box27686_26_gram1832_run0 := by decide +kernel

private def box27686_26_gram1832_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1832_run0.bind (run row27686Orientation.signs 24 0x98b696718621762186b996b898b661a59671a6218621762186b961a5819398739671a62176219740914061a587a39143))).map Grid.toRows)
private def box27686_26_gram1832_run32 : Option (Grid 12) := box27686_26_gram1832_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1832_run32_eq : (box27686_26_gram1832_run0.bind (run row27686Orientation.signs 24 0x98b696718621762186b996b898b661a59671a6218621762186b961a5819398739671a62176219740914061a587a39143)) = box27686_26_gram1832_run32 := by decide +kernel

private theorem box27686_26_gram1832_run : box27686_26_gram1830_right.bind (run row27686Orientation.signs 56 0x98b696718621762186b996b898b661a59671a6218621762186b961a5819398739671a62176219740914061a587a3914376a282a1973190314031a621914043a761a5a27382732173a653914390436352a34140313270984043a787a390a38493527380736372a3715371437170313270) = box27686_26_gram1832_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x98b696718621762186b996b898b661a59671a6218621762186b961a5819398739671a62176219740914061a587a3914376a282a1973190314031a621914043a761a5a27382732173a653914390436352a34140313270984043a787a390a38493527380736372a3715371437170313270 box27686_26_gram1832_run0_eq (box27686_26_gram1832_run32_eq)

def box27686_26_gram1832 : Tree 12 := .close 56 0x98b696718621762186b996b898b661a59671a6218621762186b961a5819398739671a62176219740914061a587a3914376a282a1973190314031a621914043a761a5a27382732173a653914390436352a34140313270984043a787a390a38493527380736372a3715371437170313270
private theorem box27686_26_gram1832_checked : box27686_26_gram1832.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1830_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1832_run (by decide +kernel)

def box27686_26_gram1830 : Tree 12 := .split 19 0x8471a9409840a051a3415031403184a787a3a0738073507387a175a1a471a371537143717031 3 7 (37794724737578) box27686_26_gram1831 box27686_26_gram1832
private theorem box27686_26_gram1830_checked : box27686_26_gram1830.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1822_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1830_run box27686_26_gram1830_left_eq box27686_26_gram1830_right_eq box27686_26_gram1831_checked box27686_26_gram1832_checked

def box27686_26_gram1822 : Tree 12 := .split 6 0x403143a787a3a34187a1a471 1 7 (-84002507784966) box27686_26_gram1823 box27686_26_gram1830
private theorem box27686_26_gram1822_checked : box27686_26_gram1822.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1821_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1822_run box27686_26_gram1822_left_eq box27686_26_gram1822_right_eq box27686_26_gram1823_checked box27686_26_gram1830_checked

private def box27686_26_gram1833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1821_right.bind (run row27686Orientation.signs 8 0x87a39140a341403143a787a1a471a341))).map Grid.toRows)
private def box27686_26_gram1833_run0 : Option (Grid 12) := box27686_26_gram1833_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1833_run0_eq : (box27686_26_gram1821_right.bind (run row27686Orientation.signs 8 0x87a39140a341403143a787a1a471a341)) = box27686_26_gram1833_run0 := by decide +kernel

private theorem box27686_26_gram1833_run : box27686_26_gram1821_right.bind (run row27686Orientation.signs 8 0x87a39140a341403143a787a1a471a341) = box27686_26_gram1833_run0 :=
  box27686_26_gram1833_run0_eq

private def box27686_26_gram1833_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1833_run0 0 0 1 7 (-84002507784966) false).map Grid.toRows)
private def box27686_26_gram1833_left : Option (Grid 12) := box27686_26_gram1833_leftRows.map Grid.ofRows
private theorem box27686_26_gram1833_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1833_run0 0 0 1 7 (-84002507784966) false = box27686_26_gram1833_left := by decide +kernel

private def box27686_26_gram1833_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1833_run0 0 0 1 7 (-84002507784966) true).map Grid.toRows)
private def box27686_26_gram1833_right : Option (Grid 12) := box27686_26_gram1833_rightRows.map Grid.ofRows
private theorem box27686_26_gram1833_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1833_run0 0 0 1 7 (-84002507784966) true = box27686_26_gram1833_right := by decide +kernel

private def box27686_26_gram1834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1833_left.bind (run row27686Orientation.signs 23 0xa341403143a790a3a341a94043a7a0735371a051a3414031984084a7a6758073507375a1a4716371437197417031))).map Grid.toRows)
private def box27686_26_gram1834_run0 : Option (Grid 12) := box27686_26_gram1834_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1834_run0_eq : (box27686_26_gram1833_left.bind (run row27686Orientation.signs 23 0xa341403143a790a3a341a94043a7a0735371a051a3414031984084a7a6758073507375a1a4716371437197417031)) = box27686_26_gram1834_run0 := by decide +kernel

private theorem box27686_26_gram1834_run : box27686_26_gram1833_left.bind (run row27686Orientation.signs 23 0xa341403143a790a3a341a94043a7a0735371a051a3414031984084a7a6758073507375a1a4716371437197417031) = box27686_26_gram1834_run0 :=
  box27686_26_gram1834_run0_eq

private def box27686_26_gram1834_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1834_run0 0 0 3 7 (37794724737578) false).map Grid.toRows)
private def box27686_26_gram1834_left : Option (Grid 12) := box27686_26_gram1834_leftRows.map Grid.ofRows
private theorem box27686_26_gram1834_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1834_run0 0 0 3 7 (37794724737578) false = box27686_26_gram1834_left := by decide +kernel

private def box27686_26_gram1834_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1834_run0 0 0 3 7 (37794724737578) true).map Grid.toRows)
private def box27686_26_gram1834_right : Option (Grid 12) := box27686_26_gram1834_rightRows.map Grid.ofRows
private theorem box27686_26_gram1834_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1834_run0 0 0 3 7 (37794724737578) true = box27686_26_gram1834_right := by decide +kernel

private def box27686_26_gram1835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1834_left.bind (run row27686Orientation.signs 32 0x869186b996b898b661a59671a6218621762186b961a596a38193987382739671a621a9409740914061a5a653914376926352403192a087a392a390a3a27352732173a0736372a3413270a940974043a77031))).map Grid.toRows)
private def box27686_26_gram1835_run0 : Option (Grid 12) := box27686_26_gram1835_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1835_run0_eq : (box27686_26_gram1834_left.bind (run row27686Orientation.signs 32 0x869186b996b898b661a59671a6218621762186b961a596a38193987382739671a621a9409740914061a5a653914376926352403192a087a392a390a3a27352732173a0736372a3413270a940974043a77031)) = box27686_26_gram1835_run0 := by decide +kernel

private def box27686_26_gram1835_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1835_run0.bind (run row27686Orientation.signs 9 0x869186b996b898b661a59671a62186217621))).map Grid.toRows)
private def box27686_26_gram1835_run32 : Option (Grid 12) := box27686_26_gram1835_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1835_run32_eq : (box27686_26_gram1835_run0.bind (run row27686Orientation.signs 9 0x869186b996b898b661a59671a62186217621)) = box27686_26_gram1835_run32 := by decide +kernel

private theorem box27686_26_gram1835_run : box27686_26_gram1834_left.bind (run row27686Orientation.signs 41 0x869186b996b898b661a59671a6218621762186b961a596a38193987382739671a621a9409740914061a5a653914376926352403192a087a392a390a3a27352732173a0736372a3413270a940974043a77031) = box27686_26_gram1835_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x869186b996b898b661a59671a6218621762186b961a596a38193987382739671a621a9409740914061a5a653914376926352403192a087a392a390a3a27352732173a0736372a3413270a940974043a77031 box27686_26_gram1835_run0_eq (box27686_26_gram1835_run32_eq)

def box27686_26_gram1835 : Tree 12 := .close 41 0x869186b996b898b661a59671a6218621762186b961a596a38193987382739671a621a9409740914061a5a653914376926352403192a087a392a390a3a27352732173a0736372a3413270a940974043a77031
private theorem box27686_26_gram1835_checked : box27686_26_gram1835.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1834_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1835_run (by decide +kernel)

private def box27686_26_gram1836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1834_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a5819398739671a621862176219740914086b961a590a381939873967382739143769263524031a62192a0a9409740914043a761a587a396a392a390a3a2735273a65396726352a341403132a0a940974043a792a390a352732173a07376a26372a341403132a03270a94043a7a273a0736371537170313270))).map Grid.toRows)
private def box27686_26_gram1836_run0 : Option (Grid 12) := box27686_26_gram1836_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1836_run0_eq : (box27686_26_gram1834_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a5819398739671a621862176219740914086b961a590a381939873967382739143769263524031a62192a0a9409740914043a761a587a396a392a390a3a2735273a65396726352a341403132a0a940974043a792a390a352732173a07376a26372a341403132a03270a94043a7a273a0736371537170313270)) = box27686_26_gram1836_run0 := by decide +kernel

private def box27686_26_gram1836_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1836_run0.bind (run row27686Orientation.signs 32 0x862186b996b898b661a5819398739671a621862176219740914086b961a590a381939873967382739143769263524031a62192a0a9409740914043a761a587a396a3))).map Grid.toRows)
private def box27686_26_gram1836_run32 : Option (Grid 12) := box27686_26_gram1836_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1836_run32_eq : (box27686_26_gram1836_run0.bind (run row27686Orientation.signs 32 0x862186b996b898b661a5819398739671a621862176219740914086b961a590a381939873967382739143769263524031a62192a0a9409740914043a761a587a396a3)) = box27686_26_gram1836_run32 := by decide +kernel

private def box27686_26_gram1836_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1836_run32.bind (run row27686Orientation.signs 1 0x8621))).map Grid.toRows)
private def box27686_26_gram1836_run64 : Option (Grid 12) := box27686_26_gram1836_run64Rows.map Grid.ofRows
private theorem box27686_26_gram1836_run64_eq : (box27686_26_gram1836_run32.bind (run row27686Orientation.signs 1 0x8621)) = box27686_26_gram1836_run64 := by decide +kernel

private theorem box27686_26_gram1836_run : box27686_26_gram1834_right.bind (run row27686Orientation.signs 65 0x862186b996b898b661a5819398739671a621862176219740914086b961a590a381939873967382739143769263524031a62192a0a9409740914043a761a587a396a392a390a3a2735273a65396726352a341403132a0a940974043a792a390a352732173a07376a26372a341403132a03270a94043a7a273a0736371537170313270) = box27686_26_gram1836_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x862186b996b898b661a5819398739671a621862176219740914086b961a590a381939873967382739143769263524031a62192a0a9409740914043a761a587a396a392a390a3a2735273a65396726352a341403132a0a940974043a792a390a352732173a07376a26372a341403132a03270a94043a7a273a0736371537170313270 box27686_26_gram1836_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x862186b996b898b661a5819398739671a621862176219740914086b961a590a381939873967382739143769263524031a62192a0a9409740914043a761a587a396a3 box27686_26_gram1836_run32_eq (box27686_26_gram1836_run64_eq))

def box27686_26_gram1836 : Tree 12 := .close 65 0x862186b996b898b661a5819398739671a621862176219740914086b961a590a381939873967382739143769263524031a62192a0a9409740914043a761a587a396a392a390a3a2735273a65396726352a341403132a0a940974043a792a390a352732173a07376a26372a341403132a03270a94043a7a273a0736371537170313270
private theorem box27686_26_gram1836_checked : box27686_26_gram1836.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1834_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1836_run (by decide +kernel)

def box27686_26_gram1834 : Tree 12 := .split 23 0xa341403143a790a3a341a94043a7a0735371a051a3414031984084a7a6758073507375a1a4716371437197417031 3 7 (37794724737578) box27686_26_gram1835 box27686_26_gram1836
private theorem box27686_26_gram1834_checked : box27686_26_gram1834.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1833_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1834_run box27686_26_gram1834_left_eq box27686_26_gram1834_right_eq box27686_26_gram1835_checked box27686_26_gram1836_checked

private def box27686_26_gram1837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1833_right.bind (run row27686Orientation.signs 14 0xa3414031a940984084a743a780a3a073a341403175a1a47143717031))).map Grid.toRows)
private def box27686_26_gram1837_run0 : Option (Grid 12) := box27686_26_gram1837_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1837_run0_eq : (box27686_26_gram1833_right.bind (run row27686Orientation.signs 14 0xa3414031a940984084a743a780a3a073a341403175a1a47143717031)) = box27686_26_gram1837_run0 := by decide +kernel

private theorem box27686_26_gram1837_run : box27686_26_gram1833_right.bind (run row27686Orientation.signs 14 0xa3414031a940984084a743a780a3a073a341403175a1a47143717031) = box27686_26_gram1837_run0 :=
  box27686_26_gram1837_run0_eq

private def box27686_26_gram1837_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1837_run0 0 0 3 7 (37794724737578) false).map Grid.toRows)
private def box27686_26_gram1837_left : Option (Grid 12) := box27686_26_gram1837_leftRows.map Grid.ofRows
private theorem box27686_26_gram1837_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1837_run0 0 0 3 7 (37794724737578) false = box27686_26_gram1837_left := by decide +kernel

private def box27686_26_gram1837_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1837_run0 0 0 3 7 (37794724737578) true).map Grid.toRows)
private def box27686_26_gram1837_right : Option (Grid 12) := box27686_26_gram1837_rightRows.map Grid.ofRows
private theorem box27686_26_gram1837_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1837_run0 0 0 3 7 (37794724737578) true = box27686_26_gram1837_right := by decide +kernel

private def box27686_26_gram1838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1837_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6967186217621632186b961a598738273217391439671a621762132a0974043a761a5a67587a3a27381732173a073a65391437692635287a1a3419731403192a03270914043a787a392a390a3a273527391436372537170313270))).map Grid.toRows)
private def box27686_26_gram1838_run0 : Option (Grid 12) := box27686_26_gram1838_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1838_run0_eq : (box27686_26_gram1837_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6967186217621632186b961a598738273217391439671a621762132a0974043a761a5a67587a3a27381732173a073a65391437692635287a1a3419731403192a03270914043a787a392a390a3a273527391436372537170313270)) = box27686_26_gram1838_run0 := by decide +kernel

private def box27686_26_gram1838_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1838_run0.bind (run row27686Orientation.signs 16 0x63b8b39898b6967186217621632186b961a598738273217391439671a6217621))).map Grid.toRows)
private def box27686_26_gram1838_run32 : Option (Grid 12) := box27686_26_gram1838_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1838_run32_eq : (box27686_26_gram1838_run0.bind (run row27686Orientation.signs 16 0x63b8b39898b6967186217621632186b961a598738273217391439671a6217621)) = box27686_26_gram1838_run32 := by decide +kernel

private theorem box27686_26_gram1838_run : box27686_26_gram1837_left.bind (run row27686Orientation.signs 48 0x63b8b39898b6967186217621632186b961a598738273217391439671a621762132a0974043a761a5a67587a3a27381732173a073a65391437692635287a1a3419731403192a03270914043a787a392a390a3a273527391436372537170313270) = box27686_26_gram1838_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x63b8b39898b6967186217621632186b961a598738273217391439671a621762132a0974043a761a5a67587a3a27381732173a073a65391437692635287a1a3419731403192a03270914043a787a392a390a3a273527391436372537170313270 box27686_26_gram1838_run0_eq (box27686_26_gram1838_run32_eq)

def box27686_26_gram1838 : Tree 12 := .close 48 0x63b8b39898b6967186217621632186b961a598738273217391439671a621762132a0974043a761a5a67587a3a27381732173a073a65391437692635287a1a3419731403192a03270914043a787a392a390a3a273527391436372537170313270
private theorem box27686_26_gram1838_checked : box27686_26_gram1838.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1837_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1838_run (by decide +kernel)

private def box27686_26_gram1839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1837_right.bind (run row27686Orientation.signs 32 0x96b898b69873967186217621974086b961a58193987382739143967197314031a62176219740914043a761a587a32173a65391439043769296726352a341403192a03270a940974043a797a392a390a3a2735273a0736372537170313270))).map Grid.toRows)
private def box27686_26_gram1839_run0 : Option (Grid 12) := box27686_26_gram1839_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1839_run0_eq : (box27686_26_gram1837_right.bind (run row27686Orientation.signs 32 0x96b898b69873967186217621974086b961a58193987382739143967197314031a62176219740914043a761a587a32173a65391439043769296726352a341403192a03270a940974043a797a392a390a3a2735273a0736372537170313270)) = box27686_26_gram1839_run0 := by decide +kernel

private def box27686_26_gram1839_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1839_run0.bind (run row27686Orientation.signs 15 0x96b898b69873967186217621974086b961a5819398738273914396719731))).map Grid.toRows)
private def box27686_26_gram1839_run32 : Option (Grid 12) := box27686_26_gram1839_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1839_run32_eq : (box27686_26_gram1839_run0.bind (run row27686Orientation.signs 15 0x96b898b69873967186217621974086b961a5819398738273914396719731)) = box27686_26_gram1839_run32 := by decide +kernel

private theorem box27686_26_gram1839_run : box27686_26_gram1837_right.bind (run row27686Orientation.signs 47 0x96b898b69873967186217621974086b961a58193987382739143967197314031a62176219740914043a761a587a32173a65391439043769296726352a341403192a03270a940974043a797a392a390a3a2735273a0736372537170313270) = box27686_26_gram1839_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x96b898b69873967186217621974086b961a58193987382739143967197314031a62176219740914043a761a587a32173a65391439043769296726352a341403192a03270a940974043a797a392a390a3a2735273a0736372537170313270 box27686_26_gram1839_run0_eq (box27686_26_gram1839_run32_eq)

def box27686_26_gram1839 : Tree 12 := .close 47 0x96b898b69873967186217621974086b961a58193987382739143967197314031a62176219740914043a761a587a32173a65391439043769296726352a341403192a03270a940974043a797a392a390a3a2735273a0736372537170313270
private theorem box27686_26_gram1839_checked : box27686_26_gram1839.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1837_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1839_run (by decide +kernel)

def box27686_26_gram1837 : Tree 12 := .split 14 0xa3414031a940984084a743a780a3a073a341403175a1a47143717031 3 7 (37794724737578) box27686_26_gram1838 box27686_26_gram1839
private theorem box27686_26_gram1837_checked : box27686_26_gram1837.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1833_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1837_run box27686_26_gram1837_left_eq box27686_26_gram1837_right_eq box27686_26_gram1838_checked box27686_26_gram1839_checked

def box27686_26_gram1833 : Tree 12 := .split 8 0x87a39140a341403143a787a1a471a341 1 7 (-84002507784966) box27686_26_gram1834 box27686_26_gram1837
private theorem box27686_26_gram1833_checked : box27686_26_gram1833.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1821_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1833_run box27686_26_gram1833_left_eq box27686_26_gram1833_right_eq box27686_26_gram1834_checked box27686_26_gram1837_checked

def box27686_26_gram1821 : Tree 12 := .split 0 0x0 1 10 (152183712950925) box27686_26_gram1822 box27686_26_gram1833
theorem box27686_26_gram1821_checked : box27686_26_gram1821.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1807_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1821_run box27686_26_gram1821_left_eq box27686_26_gram1821_right_eq box27686_26_gram1822_checked box27686_26_gram1833_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
