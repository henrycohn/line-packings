module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_31_gram2263_run : box27686_31_gram2237_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2237_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2237_right

private def box27686_31_gram2263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2237_right 0 0 1 7 (-41300402572187) false).map Grid.toRows)
private def box27686_31_gram2263_left : Option (Grid 12) := box27686_31_gram2263_leftRows.map Grid.ofRows
private theorem box27686_31_gram2263_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2237_right 0 0 1 7 (-41300402572187) false = box27686_31_gram2263_left := by decide +kernel

private def box27686_31_gram2263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2237_right 0 0 1 7 (-41300402572187) true).map Grid.toRows)
private def box27686_31_gram2263_right : Option (Grid 12) := box27686_31_gram2263_rightRows.map Grid.ofRows
private theorem box27686_31_gram2263_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2237_right 0 0 1 7 (-41300402572187) true = box27686_31_gram2263_right := by decide +kernel

private def box27686_31_gram2264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2263_left.bind (run row27686Orientation.signs 7 0x403143a7504375a1a471a3714371))).map Grid.toRows)
private def box27686_31_gram2264_run0 : Option (Grid 12) := box27686_31_gram2264_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2264_run0_eq : (box27686_31_gram2263_left.bind (run row27686Orientation.signs 7 0x403143a7504375a1a471a3714371)) = box27686_31_gram2264_run0 := by decide +kernel

private theorem box27686_31_gram2264_run : box27686_31_gram2263_left.bind (run row27686Orientation.signs 7 0x403143a7504375a1a471a3714371) = box27686_31_gram2264_run0 :=
  box27686_31_gram2264_run0_eq

private def box27686_31_gram2264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2264_run0 0 0 3 7 (98393156724221) false).map Grid.toRows)
private def box27686_31_gram2264_left : Option (Grid 12) := box27686_31_gram2264_leftRows.map Grid.ofRows
private theorem box27686_31_gram2264_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2264_run0 0 0 3 7 (98393156724221) false = box27686_31_gram2264_left := by decide +kernel

private def box27686_31_gram2264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2264_run0 0 0 3 7 (98393156724221) true).map Grid.toRows)
private def box27686_31_gram2264_right : Option (Grid 12) := box27686_31_gram2264_rightRows.map Grid.ofRows
private theorem box27686_31_gram2264_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2264_run0 0 0 3 7 (98393156724221) true = box27686_31_gram2264_right := by decide +kernel

private def box27686_31_gram2265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2264_left.bind (run row27686Orientation.signs 17 0x6372984084a084938073403198a03270a94087a32173a0738073a072537143717031))).map Grid.toRows)
private def box27686_31_gram2265_run0 : Option (Grid 12) := box27686_31_gram2265_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2265_run0_eq : (box27686_31_gram2264_left.bind (run row27686Orientation.signs 17 0x6372984084a084938073403198a03270a94087a32173a0738073a072537143717031)) = box27686_31_gram2265_run0 := by decide +kernel

private theorem box27686_31_gram2265_run : box27686_31_gram2264_left.bind (run row27686Orientation.signs 17 0x6372984084a084938073403198a03270a94087a32173a0738073a072537143717031) = box27686_31_gram2265_run0 :=
  box27686_31_gram2265_run0_eq

private def box27686_31_gram2265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2265_run0 0 0 1 10 (114460207341168) false).map Grid.toRows)
private def box27686_31_gram2265_left : Option (Grid 12) := box27686_31_gram2265_leftRows.map Grid.ofRows
private theorem box27686_31_gram2265_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2265_run0 0 0 1 10 (114460207341168) false = box27686_31_gram2265_left := by decide +kernel

private def box27686_31_gram2265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2265_run0 0 0 1 10 (114460207341168) true).map Grid.toRows)
private def box27686_31_gram2265_right : Option (Grid 12) := box27686_31_gram2265_rightRows.map Grid.ofRows
private theorem box27686_31_gram2265_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2265_run0 0 0 1 10 (114460207341168) true = box27686_31_gram2265_right := by decide +kernel

private def box27686_31_gram2266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2265_left.bind (run row27686Orientation.signs 18 0x61a5a6537653635263727653637276536372527376536372537132a0a073765375a1a371))).map Grid.toRows)
private def box27686_31_gram2266_run0 : Option (Grid 12) := box27686_31_gram2266_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2266_run0_eq : (box27686_31_gram2265_left.bind (run row27686Orientation.signs 18 0x61a5a6537653635263727653637276536372527376536372537132a0a073765375a1a371)) = box27686_31_gram2266_run0 := by decide +kernel

private theorem box27686_31_gram2266_run : box27686_31_gram2265_left.bind (run row27686Orientation.signs 18 0x61a5a6537653635263727653637276536372527376536372537132a0a073765375a1a371) = box27686_31_gram2266_run0 :=
  box27686_31_gram2266_run0_eq

private def box27686_31_gram2266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2266_run0 0 0 1 7 (-46737551794285) false).map Grid.toRows)
private def box27686_31_gram2266_left : Option (Grid 12) := box27686_31_gram2266_leftRows.map Grid.ofRows
private theorem box27686_31_gram2266_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2266_run0 0 0 1 7 (-46737551794285) false = box27686_31_gram2266_left := by decide +kernel

private def box27686_31_gram2266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2266_run0 0 0 1 7 (-46737551794285) true).map Grid.toRows)
private def box27686_31_gram2266_right : Option (Grid 12) := box27686_31_gram2266_rightRows.map Grid.ofRows
private theorem box27686_31_gram2266_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2266_run0 0 0 1 7 (-46737551794285) true = box27686_31_gram2266_right := by decide +kernel

private def box27686_31_gram2267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2266_left.bind (run row27686Orientation.signs 32 0x409898b6967597838073984390438671954197314031762184a021a043a7617587a38193a273a07380739143a072763275a154a1a471a3716371437132717031))).map Grid.toRows)
private def box27686_31_gram2267_run0 : Option (Grid 12) := box27686_31_gram2267_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2267_run0_eq : (box27686_31_gram2266_left.bind (run row27686Orientation.signs 32 0x409898b6967597838073984390438671954197314031762184a021a043a7617587a38193a273a07380739143a072763275a154a1a471a3716371437132717031)) = box27686_31_gram2267_run0 := by decide +kernel

private theorem box27686_31_gram2267_run : box27686_31_gram2266_left.bind (run row27686Orientation.signs 32 0x409898b6967597838073984390438671954197314031762184a021a043a7617587a38193a273a07380739143a072763275a154a1a471a3716371437132717031) = box27686_31_gram2267_run0 :=
  box27686_31_gram2267_run0_eq

def box27686_31_gram2267 : Tree 12 := .close 32 0x409898b6967597838073984390438671954197314031762184a021a043a7617587a38193a273a07380739143a072763275a154a1a471a3716371437132717031
private theorem box27686_31_gram2267_checked : box27686_31_gram2267.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2266_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2267_run (by decide +kernel)

private def box27686_31_gram2268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2266_right.bind (run row27686Orientation.signs 32 0x862186b996b896758675617598a3819397838673857382739541762121a03270a94032a761a587a3a273a073a6539143a07275a1a4715471a3716371537143717031))).map Grid.toRows)
private def box27686_31_gram2268_run0 : Option (Grid 12) := box27686_31_gram2268_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2268_run0_eq : (box27686_31_gram2266_right.bind (run row27686Orientation.signs 32 0x862186b996b896758675617598a3819397838673857382739541762121a03270a94032a761a587a3a273a073a6539143a07275a1a4715471a3716371537143717031)) = box27686_31_gram2268_run0 := by decide +kernel

private def box27686_31_gram2268_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2268_run0.bind (run row27686Orientation.signs 1 0x8621))).map Grid.toRows)
private def box27686_31_gram2268_run32 : Option (Grid 12) := box27686_31_gram2268_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2268_run32_eq : (box27686_31_gram2268_run0.bind (run row27686Orientation.signs 1 0x8621)) = box27686_31_gram2268_run32 := by decide +kernel

private theorem box27686_31_gram2268_run : box27686_31_gram2266_right.bind (run row27686Orientation.signs 33 0x862186b996b896758675617598a3819397838673857382739541762121a03270a94032a761a587a3a273a073a6539143a07275a1a4715471a3716371537143717031) = box27686_31_gram2268_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x862186b996b896758675617598a3819397838673857382739541762121a03270a94032a761a587a3a273a073a6539143a07275a1a4715471a3716371537143717031 box27686_31_gram2268_run0_eq (box27686_31_gram2268_run32_eq)

def box27686_31_gram2268 : Tree 12 := .close 33 0x862186b996b896758675617598a3819397838673857382739541762121a03270a94032a761a587a3a273a073a6539143a07275a1a4715471a3716371537143717031
private theorem box27686_31_gram2268_checked : box27686_31_gram2268.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2266_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2268_run (by decide +kernel)

def box27686_31_gram2266 : Tree 12 := .split 18 0x61a5a6537653635263727653637276536372527376536372537132a0a073765375a1a371 1 7 (-46737551794285) box27686_31_gram2267 box27686_31_gram2268
private theorem box27686_31_gram2266_checked : box27686_31_gram2266.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2265_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2266_run box27686_31_gram2266_left_eq box27686_31_gram2266_right_eq box27686_31_gram2267_checked box27686_31_gram2268_checked

private def box27686_31_gram2269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2265_right.bind (run row27686Orientation.signs 32 0x96b898b696718671762186b996b89675617586217621617598a3762121a0a94061a59753a65376536352a051954150319740a27382735273984391436372537184a043a732a787a3a073765375a154a1a471a371))).map Grid.toRows)
private def box27686_31_gram2269_run0 : Option (Grid 12) := box27686_31_gram2269_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2269_run0_eq : (box27686_31_gram2265_right.bind (run row27686Orientation.signs 32 0x96b898b696718671762186b996b89675617586217621617598a3762121a0a94061a59753a65376536352a051954150319740a27382735273984391436372537184a043a732a787a3a073765375a154a1a471a371)) = box27686_31_gram2269_run0 := by decide +kernel

private def box27686_31_gram2269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2269_run0.bind (run row27686Orientation.signs 10 0x96b898b696718671762186b996b8967561758621))).map Grid.toRows)
private def box27686_31_gram2269_run32 : Option (Grid 12) := box27686_31_gram2269_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2269_run32_eq : (box27686_31_gram2269_run0.bind (run row27686Orientation.signs 10 0x96b898b696718671762186b996b8967561758621)) = box27686_31_gram2269_run32 := by decide +kernel

private theorem box27686_31_gram2269_run : box27686_31_gram2265_right.bind (run row27686Orientation.signs 42 0x96b898b696718671762186b996b89675617586217621617598a3762121a0a94061a59753a65376536352a051954150319740a27382735273984391436372537184a043a732a787a3a073765375a154a1a471a371) = box27686_31_gram2269_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x96b898b696718671762186b996b89675617586217621617598a3762121a0a94061a59753a65376536352a051954150319740a27382735273984391436372537184a043a732a787a3a073765375a154a1a471a371 box27686_31_gram2269_run0_eq (box27686_31_gram2269_run32_eq)

def box27686_31_gram2269 : Tree 12 := .close 42 0x96b898b696718671762186b996b89675617586217621617598a3762121a0a94061a59753a65376536352a051954150319740a27382735273984391436372537184a043a732a787a3a073765375a154a1a471a371
private theorem box27686_31_gram2269_checked : box27686_31_gram2269.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2265_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2269_run (by decide +kernel)

def box27686_31_gram2265 : Tree 12 := .split 17 0x6372984084a084938073403198a03270a94087a32173a0738073a072537143717031 1 10 (114460207341168) box27686_31_gram2266 box27686_31_gram2269
private theorem box27686_31_gram2265_checked : box27686_31_gram2265.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2264_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2265_run box27686_31_gram2265_left_eq box27686_31_gram2265_right_eq box27686_31_gram2266_checked box27686_31_gram2269_checked

private def box27686_31_gram2270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2264_right.bind (run row27686Orientation.signs 21 0x637298407653637284a084938073403198a03270a94032a787a3a07380739143a072a371537143717031))).map Grid.toRows)
private def box27686_31_gram2270_run0 : Option (Grid 12) := box27686_31_gram2270_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2270_run0_eq : (box27686_31_gram2264_right.bind (run row27686Orientation.signs 21 0x637298407653637284a084938073403198a03270a94032a787a3a07380739143a072a371537143717031)) = box27686_31_gram2270_run0 := by decide +kernel

private theorem box27686_31_gram2270_run : box27686_31_gram2264_right.bind (run row27686Orientation.signs 21 0x637298407653637284a084938073403198a03270a94032a787a3a07380739143a072a371537143717031) = box27686_31_gram2270_run0 :=
  box27686_31_gram2270_run0_eq

private def box27686_31_gram2270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2270_run0 0 0 1 10 (114460207341168) false).map Grid.toRows)
private def box27686_31_gram2270_left : Option (Grid 12) := box27686_31_gram2270_leftRows.map Grid.ofRows
private theorem box27686_31_gram2270_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2270_run0 0 0 1 10 (114460207341168) false = box27686_31_gram2270_left := by decide +kernel

private def box27686_31_gram2270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2270_run0 0 0 1 10 (114460207341168) true).map Grid.toRows)
private def box27686_31_gram2270_right : Option (Grid 12) := box27686_31_gram2270_rightRows.map Grid.ofRows
private theorem box27686_31_gram2270_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2270_run0 0 0 1 10 (114460207341168) true = box27686_31_gram2270_right := by decide +kernel

private def box27686_31_gram2271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2270_left.bind (run row27686Orientation.signs 13 0x637250315273765363725371403143a787a3765375a1a471a371))).map Grid.toRows)
private def box27686_31_gram2271_run0 : Option (Grid 12) := box27686_31_gram2271_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2271_run0_eq : (box27686_31_gram2270_left.bind (run row27686Orientation.signs 13 0x637250315273765363725371403143a787a3765375a1a471a371)) = box27686_31_gram2271_run0 := by decide +kernel

private theorem box27686_31_gram2271_run : box27686_31_gram2270_left.bind (run row27686Orientation.signs 13 0x637250315273765363725371403143a787a3765375a1a471a371) = box27686_31_gram2271_run0 :=
  box27686_31_gram2271_run0_eq

private def box27686_31_gram2271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2271_run0 0 0 1 7 (-46737551794285) false).map Grid.toRows)
private def box27686_31_gram2271_left : Option (Grid 12) := box27686_31_gram2271_leftRows.map Grid.ofRows
private theorem box27686_31_gram2271_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2271_run0 0 0 1 7 (-46737551794285) false = box27686_31_gram2271_left := by decide +kernel

private def box27686_31_gram2271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2271_run0 0 0 1 7 (-46737551794285) true).map Grid.toRows)
private def box27686_31_gram2271_right : Option (Grid 12) := box27686_31_gram2271_rightRows.map Grid.ofRows
private theorem box27686_31_gram2271_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2271_run0 0 0 1 7 (-46737551794285) true = box27686_31_gram2271_right := by decide +kernel

private def box27686_31_gram2272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2271_left.bind (run row27686Orientation.signs 32 0x762121a07680618086b960a996b89675867561758193978385738073984395715371a271974195418621762184a082a021a0a94043a761a5a67587a3a983a2732173a0738073a65391439043a0726072635275a154a1a471a3715371437132717031))).map Grid.toRows)
private def box27686_31_gram2272_run0 : Option (Grid 12) := box27686_31_gram2272_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2272_run0_eq : (box27686_31_gram2271_left.bind (run row27686Orientation.signs 32 0x762121a07680618086b960a996b89675867561758193978385738073984395715371a271974195418621762184a082a021a0a94043a761a5a67587a3a983a2732173a0738073a65391439043a0726072635275a154a1a471a3715371437132717031)) = box27686_31_gram2272_run0 := by decide +kernel

private def box27686_31_gram2272_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2272_run0.bind (run row27686Orientation.signs 17 0x762121a07680618086b960a996b89675867561758193978385738073984395715371))).map Grid.toRows)
private def box27686_31_gram2272_run32 : Option (Grid 12) := box27686_31_gram2272_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2272_run32_eq : (box27686_31_gram2272_run0.bind (run row27686Orientation.signs 17 0x762121a07680618086b960a996b89675867561758193978385738073984395715371)) = box27686_31_gram2272_run32 := by decide +kernel

private theorem box27686_31_gram2272_run : box27686_31_gram2271_left.bind (run row27686Orientation.signs 49 0x762121a07680618086b960a996b89675867561758193978385738073984395715371a271974195418621762184a082a021a0a94043a761a5a67587a3a983a2732173a0738073a65391439043a0726072635275a154a1a471a3715371437132717031) = box27686_31_gram2272_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x762121a07680618086b960a996b89675867561758193978385738073984395715371a271974195418621762184a082a021a0a94043a761a5a67587a3a983a2732173a0738073a65391439043a0726072635275a154a1a471a3715371437132717031 box27686_31_gram2272_run0_eq (box27686_31_gram2272_run32_eq)

def box27686_31_gram2272 : Tree 12 := .close 49 0x762121a07680618086b960a996b89675867561758193978385738073984395715371a271974195418621762184a082a021a0a94043a761a5a67587a3a983a2732173a0738073a65391439043a0726072635275a154a1a471a3715371437132717031
private theorem box27686_31_gram2272_checked : box27686_31_gram2272.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2271_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2272_run (by decide +kernel)

private def box27686_31_gram2273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2271_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b8967586756175819397838673857382739843914376325371954184a063703270213043a732a7607587a3a073807376539143a072607275a154a1a4715471a3716371537143717031))).map Grid.toRows)
private def box27686_31_gram2273_run0 : Option (Grid 12) := box27686_31_gram2273_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2273_run0_eq : (box27686_31_gram2271_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b8967586756175819397838673857382739843914376325371954184a063703270213043a732a7607587a3a073807376539143a072607275a154a1a4715471a3716371537143717031)) = box27686_31_gram2273_run0 := by decide +kernel

private def box27686_31_gram2273_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2273_run0.bind (run row27686Orientation.signs 9 0x81628132826186b996b89675867561758193))).map Grid.toRows)
private def box27686_31_gram2273_run32 : Option (Grid 12) := box27686_31_gram2273_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2273_run32_eq : (box27686_31_gram2273_run0.bind (run row27686Orientation.signs 9 0x81628132826186b996b89675867561758193)) = box27686_31_gram2273_run32 := by decide +kernel

private theorem box27686_31_gram2273_run : box27686_31_gram2271_right.bind (run row27686Orientation.signs 41 0x81628132826186b996b8967586756175819397838673857382739843914376325371954184a063703270213043a732a7607587a3a073807376539143a072607275a154a1a4715471a3716371537143717031) = box27686_31_gram2273_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x81628132826186b996b8967586756175819397838673857382739843914376325371954184a063703270213043a732a7607587a3a073807376539143a072607275a154a1a4715471a3716371537143717031 box27686_31_gram2273_run0_eq (box27686_31_gram2273_run32_eq)

def box27686_31_gram2273 : Tree 12 := .close 41 0x81628132826186b996b8967586756175819397838673857382739843914376325371954184a063703270213043a732a7607587a3a073807376539143a072607275a154a1a4715471a3716371537143717031
private theorem box27686_31_gram2273_checked : box27686_31_gram2273.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2271_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2273_run (by decide +kernel)

def box27686_31_gram2271 : Tree 12 := .split 13 0x637250315273765363725371403143a787a3765375a1a471a371 1 7 (-46737551794285) box27686_31_gram2272 box27686_31_gram2273
private theorem box27686_31_gram2271_checked : box27686_31_gram2271.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2270_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2271_run box27686_31_gram2271_left_eq box27686_31_gram2271_right_eq box27686_31_gram2272_checked box27686_31_gram2273_checked

private def box27686_31_gram2274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2270_right.bind (run row27686Orientation.signs 32 0x98b698a3a382967182618621762186b996b89675617586217621617598a37621a94061a5a65376536352a27382735273975352a1957153719541213032a787a375a154a1a471a371))).map Grid.toRows)
private def box27686_31_gram2274_run0 : Option (Grid 12) := box27686_31_gram2274_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2274_run0_eq : (box27686_31_gram2270_right.bind (run row27686Orientation.signs 32 0x98b698a3a382967182618621762186b996b89675617586217621617598a37621a94061a5a65376536352a27382735273975352a1957153719541213032a787a375a154a1a471a371)) = box27686_31_gram2274_run0 := by decide +kernel

private def box27686_31_gram2274_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2274_run0.bind (run row27686Orientation.signs 4 0x98b698a3a3829671))).map Grid.toRows)
private def box27686_31_gram2274_run32 : Option (Grid 12) := box27686_31_gram2274_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2274_run32_eq : (box27686_31_gram2274_run0.bind (run row27686Orientation.signs 4 0x98b698a3a3829671)) = box27686_31_gram2274_run32 := by decide +kernel

private theorem box27686_31_gram2274_run : box27686_31_gram2270_right.bind (run row27686Orientation.signs 36 0x98b698a3a382967182618621762186b996b89675617586217621617598a37621a94061a5a65376536352a27382735273975352a1957153719541213032a787a375a154a1a471a371) = box27686_31_gram2274_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x98b698a3a382967182618621762186b996b89675617586217621617598a37621a94061a5a65376536352a27382735273975352a1957153719541213032a787a375a154a1a471a371 box27686_31_gram2274_run0_eq (box27686_31_gram2274_run32_eq)

def box27686_31_gram2274 : Tree 12 := .close 36 0x98b698a3a382967182618621762186b996b89675617586217621617598a37621a94061a5a65376536352a27382735273975352a1957153719541213032a787a375a154a1a471a371
private theorem box27686_31_gram2274_checked : box27686_31_gram2274.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2270_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2274_run (by decide +kernel)

def box27686_31_gram2270 : Tree 12 := .split 21 0x637298407653637284a084938073403198a03270a94032a787a3a07380739143a072a371537143717031 1 10 (114460207341168) box27686_31_gram2271 box27686_31_gram2274
private theorem box27686_31_gram2270_checked : box27686_31_gram2270.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2264_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2270_run box27686_31_gram2270_left_eq box27686_31_gram2270_right_eq box27686_31_gram2271_checked box27686_31_gram2274_checked

def box27686_31_gram2264 : Tree 12 := .split 7 0x403143a7504375a1a471a3714371 3 7 (98393156724221) box27686_31_gram2265 box27686_31_gram2270
private theorem box27686_31_gram2264_checked : box27686_31_gram2264.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2263_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2264_run box27686_31_gram2264_left_eq box27686_31_gram2264_right_eq box27686_31_gram2265_checked box27686_31_gram2270_checked

private def box27686_31_gram2275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2263_right.bind (run row27686Orientation.signs 2 0x507375a1))).map Grid.toRows)
private def box27686_31_gram2275_run0 : Option (Grid 12) := box27686_31_gram2275_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2275_run0_eq : (box27686_31_gram2263_right.bind (run row27686Orientation.signs 2 0x507375a1)) = box27686_31_gram2275_run0 := by decide +kernel

private theorem box27686_31_gram2275_run : box27686_31_gram2263_right.bind (run row27686Orientation.signs 2 0x507375a1) = box27686_31_gram2275_run0 :=
  box27686_31_gram2275_run0_eq

private def box27686_31_gram2275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2275_run0 0 0 3 7 (98393156724221) false).map Grid.toRows)
private def box27686_31_gram2275_left : Option (Grid 12) := box27686_31_gram2275_leftRows.map Grid.ofRows
private theorem box27686_31_gram2275_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2275_run0 0 0 3 7 (98393156724221) false = box27686_31_gram2275_left := by decide +kernel

private def box27686_31_gram2275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2275_run0 0 0 3 7 (98393156724221) true).map Grid.toRows)
private def box27686_31_gram2275_right : Option (Grid 12) := box27686_31_gram2275_rightRows.map Grid.ofRows
private theorem box27686_31_gram2275_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2275_run0 0 0 3 7 (98393156724221) true = box27686_31_gram2275_right := by decide +kernel

private def box27686_31_gram2276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2275_left.bind (run row27686Orientation.signs 13 0x637276536372327084a732a787a32173a073a072a37153717031))).map Grid.toRows)
private def box27686_31_gram2276_run0 : Option (Grid 12) := box27686_31_gram2276_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2276_run0_eq : (box27686_31_gram2275_left.bind (run row27686Orientation.signs 13 0x637276536372327084a732a787a32173a073a072a37153717031)) = box27686_31_gram2276_run0 := by decide +kernel

private theorem box27686_31_gram2276_run : box27686_31_gram2275_left.bind (run row27686Orientation.signs 13 0x637276536372327084a732a787a32173a073a072a37153717031) = box27686_31_gram2276_run0 :=
  box27686_31_gram2276_run0_eq

private def box27686_31_gram2276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2276_run0 0 0 1 10 (114460207341168) false).map Grid.toRows)
private def box27686_31_gram2276_left : Option (Grid 12) := box27686_31_gram2276_leftRows.map Grid.ofRows
private theorem box27686_31_gram2276_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2276_run0 0 0 1 10 (114460207341168) false = box27686_31_gram2276_left := by decide +kernel

private def box27686_31_gram2276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2276_run0 0 0 1 10 (114460207341168) true).map Grid.toRows)
private def box27686_31_gram2276_right : Option (Grid 12) := box27686_31_gram2276_rightRows.map Grid.ofRows
private theorem box27686_31_gram2276_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2276_run0 0 0 1 10 (114460207341168) true = box27686_31_gram2276_right := by decide +kernel

private def box27686_31_gram2277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2276_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186717621984086b996b898b66175817387a196718671762184a0984096b861758173807387a18671762184a09840617581738073975387a19541762184a0974061a5a6537653914363525371405121a043a787a3a27352738173a073807387a175a154a150a1a471a371))).map Grid.toRows)
private def box27686_31_gram2277_run0 : Option (Grid 12) := box27686_31_gram2277_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2277_run0_eq : (box27686_31_gram2276_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186717621984086b996b898b66175817387a196718671762184a0984096b861758173807387a18671762184a09840617581738073975387a19541762184a0974061a5a6537653914363525371405121a043a787a3a27352738173a073807387a175a154a150a1a471a371)) = box27686_31_gram2277_run0 := by decide +kernel

private def box27686_31_gram2277_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2277_run0.bind (run row27686Orientation.signs 25 0x86b996b898b6967186717621984086b996b898b66175817387a196718671762184a0984096b861758173807387a186717621))).map Grid.toRows)
private def box27686_31_gram2277_run32 : Option (Grid 12) := box27686_31_gram2277_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2277_run32_eq : (box27686_31_gram2277_run0.bind (run row27686Orientation.signs 25 0x86b996b898b6967186717621984086b996b898b66175817387a196718671762184a0984096b861758173807387a186717621)) = box27686_31_gram2277_run32 := by decide +kernel

private theorem box27686_31_gram2277_run : box27686_31_gram2276_left.bind (run row27686Orientation.signs 57 0x86b996b898b6967186717621984086b996b898b66175817387a196718671762184a0984096b861758173807387a18671762184a09840617581738073975387a19541762184a0974061a5a6537653914363525371405121a043a787a3a27352738173a073807387a175a154a150a1a471a371) = box27686_31_gram2277_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x86b996b898b6967186717621984086b996b898b66175817387a196718671762184a0984096b861758173807387a18671762184a09840617581738073975387a19541762184a0974061a5a6537653914363525371405121a043a787a3a27352738173a073807387a175a154a150a1a471a371 box27686_31_gram2277_run0_eq (box27686_31_gram2277_run32_eq)

def box27686_31_gram2277 : Tree 12 := .close 57 0x86b996b898b6967186717621984086b996b898b66175817387a196718671762184a0984096b861758173807387a18671762184a09840617581738073975387a19541762184a0974061a5a6537653914363525371405121a043a787a3a27352738173a073807387a175a154a150a1a471a371
private theorem box27686_31_gram2277_checked : box27686_31_gram2277.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2276_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2277_run (by decide +kernel)

private def box27686_31_gram2278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2276_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b6967561758671762198409740213061758173975387a1405195415031762184a032a021a761a5a2738073a65376539143635253714051213043a732a787a35273a07375a154a150a1a471a371))).map Grid.toRows)
private def box27686_31_gram2278_run0 : Option (Grid 12) := box27686_31_gram2278_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2278_run0_eq : (box27686_31_gram2276_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b6967561758671762198409740213061758173975387a1405195415031762184a032a021a761a5a2738073a65376539143635253714051213043a732a787a35273a07375a154a150a1a471a371)) = box27686_31_gram2278_run0 := by decide +kernel

private def box27686_31_gram2278_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2278_run0.bind (run row27686Orientation.signs 12 0x70627681608186b996b898b6967561758671762198409740))).map Grid.toRows)
private def box27686_31_gram2278_run32 : Option (Grid 12) := box27686_31_gram2278_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2278_run32_eq : (box27686_31_gram2278_run0.bind (run row27686Orientation.signs 12 0x70627681608186b996b898b6967561758671762198409740)) = box27686_31_gram2278_run32 := by decide +kernel

private theorem box27686_31_gram2278_run : box27686_31_gram2276_right.bind (run row27686Orientation.signs 44 0x70627681608186b996b898b6967561758671762198409740213061758173975387a1405195415031762184a032a021a761a5a2738073a65376539143635253714051213043a732a787a35273a07375a154a150a1a471a371) = box27686_31_gram2278_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x70627681608186b996b898b6967561758671762198409740213061758173975387a1405195415031762184a032a021a761a5a2738073a65376539143635253714051213043a732a787a35273a07375a154a150a1a471a371 box27686_31_gram2278_run0_eq (box27686_31_gram2278_run32_eq)

def box27686_31_gram2278 : Tree 12 := .close 44 0x70627681608186b996b898b6967561758671762198409740213061758173975387a1405195415031762184a032a021a761a5a2738073a65376539143635253714051213043a732a787a35273a07375a154a150a1a471a371
private theorem box27686_31_gram2278_checked : box27686_31_gram2278.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2276_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2278_run (by decide +kernel)

def box27686_31_gram2276 : Tree 12 := .split 13 0x637276536372327084a732a787a32173a073a072a37153717031 1 10 (114460207341168) box27686_31_gram2277 box27686_31_gram2278
private theorem box27686_31_gram2276_checked : box27686_31_gram2276.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2275_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2276_run box27686_31_gram2276_left_eq box27686_31_gram2276_right_eq box27686_31_gram2277_checked box27686_31_gram2278_checked

private def box27686_31_gram2279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2275_right.bind (run row27686Orientation.signs 13 0x632060212130327084a732a787a3a073a0726072a37153717031))).map Grid.toRows)
private def box27686_31_gram2279_run0 : Option (Grid 12) := box27686_31_gram2279_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2279_run0_eq : (box27686_31_gram2275_right.bind (run row27686Orientation.signs 13 0x632060212130327084a732a787a3a073a0726072a37153717031)) = box27686_31_gram2279_run0 := by decide +kernel

private theorem box27686_31_gram2279_run : box27686_31_gram2275_right.bind (run row27686Orientation.signs 13 0x632060212130327084a732a787a3a073a0726072a37153717031) = box27686_31_gram2279_run0 :=
  box27686_31_gram2279_run0_eq

private def box27686_31_gram2279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2279_run0 0 0 1 10 (114460207341168) false).map Grid.toRows)
private def box27686_31_gram2279_left : Option (Grid 12) := box27686_31_gram2279_leftRows.map Grid.ofRows
private theorem box27686_31_gram2279_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2279_run0 0 0 1 10 (114460207341168) false = box27686_31_gram2279_left := by decide +kernel

private def box27686_31_gram2279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2279_run0 0 0 1 10 (114460207341168) true).map Grid.toRows)
private def box27686_31_gram2279_right : Option (Grid 12) := box27686_31_gram2279_rightRows.map Grid.ofRows
private theorem box27686_31_gram2279_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2279_run0 0 0 1 10 (114460207341168) true = box27686_31_gram2279_right := by decide +kernel

private def box27686_31_gram2280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2279_left.bind (run row27686Orientation.signs 32 0x409898b696718671762186b996b898b696756175867176219840617597539541762184a0974061a58073a6537653914363525371405143a787a3527375a154a152a150a1a471a371))).map Grid.toRows)
private def box27686_31_gram2280_run0 : Option (Grid 12) := box27686_31_gram2280_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2280_run0_eq : (box27686_31_gram2279_left.bind (run row27686Orientation.signs 32 0x409898b696718671762186b996b898b696756175867176219840617597539541762184a0974061a58073a6537653914363525371405143a787a3527375a154a152a150a1a471a371)) = box27686_31_gram2280_run0 := by decide +kernel

private def box27686_31_gram2280_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2280_run0.bind (run row27686Orientation.signs 4 0x409898b696718671))).map Grid.toRows)
private def box27686_31_gram2280_run32 : Option (Grid 12) := box27686_31_gram2280_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2280_run32_eq : (box27686_31_gram2280_run0.bind (run row27686Orientation.signs 4 0x409898b696718671)) = box27686_31_gram2280_run32 := by decide +kernel

private theorem box27686_31_gram2280_run : box27686_31_gram2279_left.bind (run row27686Orientation.signs 36 0x409898b696718671762186b996b898b696756175867176219840617597539541762184a0974061a58073a6537653914363525371405143a787a3527375a154a152a150a1a471a371) = box27686_31_gram2280_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x409898b696718671762186b996b898b696756175867176219840617597539541762184a0974061a58073a6537653914363525371405143a787a3527375a154a152a150a1a471a371 box27686_31_gram2280_run0_eq (box27686_31_gram2280_run32_eq)

def box27686_31_gram2280 : Tree 12 := .close 36 0x409898b696718671762186b996b898b696756175867176219840617597539541762184a0974061a58073a6537653914363525371405143a787a3527375a154a152a150a1a471a371
private theorem box27686_31_gram2280_checked : box27686_31_gram2280.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2279_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2280_run (by decide +kernel)

private def box27686_31_gram2281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2279_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758671762198402130321021a76175817397539541762184a09143615252a15371a2714051213043a732a721a7a2735273a0738073765387a175a154a150a1a471a371))).map Grid.toRows)
private def box27686_31_gram2281_run0 : Option (Grid 12) := box27686_31_gram2281_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2281_run0_eq : (box27686_31_gram2279_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758671762198402130321021a76175817397539541762184a09143615252a15371a2714051213043a732a721a7a2735273a0738073765387a175a154a150a1a471a371)) = box27686_31_gram2281_run0 := by decide +kernel

private def box27686_31_gram2281_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2281_run0.bind (run row27686Orientation.signs 5 0x86b996b898b696758671))).map Grid.toRows)
private def box27686_31_gram2281_run32 : Option (Grid 12) := box27686_31_gram2281_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2281_run32_eq : (box27686_31_gram2281_run0.bind (run row27686Orientation.signs 5 0x86b996b898b696758671)) = box27686_31_gram2281_run32 := by decide +kernel

private theorem box27686_31_gram2281_run : box27686_31_gram2279_right.bind (run row27686Orientation.signs 37 0x86b996b898b696758671762198402130321021a76175817397539541762184a09143615252a15371a2714051213043a732a721a7a2735273a0738073765387a175a154a150a1a471a371) = box27686_31_gram2281_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x86b996b898b696758671762198402130321021a76175817397539541762184a09143615252a15371a2714051213043a732a721a7a2735273a0738073765387a175a154a150a1a471a371 box27686_31_gram2281_run0_eq (box27686_31_gram2281_run32_eq)

def box27686_31_gram2281 : Tree 12 := .close 37 0x86b996b898b696758671762198402130321021a76175817397539541762184a09143615252a15371a2714051213043a732a721a7a2735273a0738073765387a175a154a150a1a471a371
private theorem box27686_31_gram2281_checked : box27686_31_gram2281.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2279_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2281_run (by decide +kernel)

def box27686_31_gram2279 : Tree 12 := .split 13 0x632060212130327084a732a787a3a073a0726072a37153717031 1 10 (114460207341168) box27686_31_gram2280 box27686_31_gram2281
private theorem box27686_31_gram2279_checked : box27686_31_gram2279.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2275_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2279_run box27686_31_gram2279_left_eq box27686_31_gram2279_right_eq box27686_31_gram2280_checked box27686_31_gram2281_checked

def box27686_31_gram2275 : Tree 12 := .split 2 0x507375a1 3 7 (98393156724221) box27686_31_gram2276 box27686_31_gram2279
private theorem box27686_31_gram2275_checked : box27686_31_gram2275.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2263_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2275_run box27686_31_gram2275_left_eq box27686_31_gram2275_right_eq box27686_31_gram2276_checked box27686_31_gram2279_checked

def box27686_31_gram2263 : Tree 12 := .split 0 0x0 1 7 (-41300402572187) box27686_31_gram2264 box27686_31_gram2275
theorem box27686_31_gram2263_checked : box27686_31_gram2263.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2237_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2263_run box27686_31_gram2263_left_eq box27686_31_gram2263_right_eq box27686_31_gram2264_checked box27686_31_gram2275_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
