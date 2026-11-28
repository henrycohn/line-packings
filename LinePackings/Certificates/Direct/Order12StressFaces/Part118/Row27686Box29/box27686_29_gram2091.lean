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
private def box27686_29_gram2091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2090_left.bind (run row27686Orientation.signs 2 0x92303270))).map Grid.toRows)
private def box27686_29_gram2091_run0 : Option (Grid 12) := box27686_29_gram2091_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2091_run0_eq : (box27686_29_gram2090_left.bind (run row27686Orientation.signs 2 0x92303270)) = box27686_29_gram2091_run0 := by decide +kernel

private theorem box27686_29_gram2091_run : box27686_29_gram2090_left.bind (run row27686Orientation.signs 2 0x92303270) = box27686_29_gram2091_run0 :=
  box27686_29_gram2091_run0_eq

private def box27686_29_gram2091_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2091_run0 0 0 1 10 (130578416770589) false).map Grid.toRows)
private def box27686_29_gram2091_left : Option (Grid 12) := box27686_29_gram2091_leftRows.map Grid.ofRows
private theorem box27686_29_gram2091_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2091_run0 0 0 1 10 (130578416770589) false = box27686_29_gram2091_left := by decide +kernel

private def box27686_29_gram2091_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2091_run0 0 0 1 10 (130578416770589) true).map Grid.toRows)
private def box27686_29_gram2091_right : Option (Grid 12) := box27686_29_gram2091_rightRows.map Grid.ofRows
private theorem box27686_29_gram2091_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2091_run0 0 0 1 10 (130578416770589) true = box27686_29_gram2091_right := by decide +kernel

private theorem box27686_29_gram2092_run : box27686_29_gram2091_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2091_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2091_left

private def box27686_29_gram2092_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2091_left 0 0 1 7 (-84480856542188) false).map Grid.toRows)
private def box27686_29_gram2092_left : Option (Grid 12) := box27686_29_gram2092_leftRows.map Grid.ofRows
private theorem box27686_29_gram2092_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2091_left 0 0 1 7 (-84480856542188) false = box27686_29_gram2092_left := by decide +kernel

private def box27686_29_gram2092_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2091_left 0 0 1 7 (-84480856542188) true).map Grid.toRows)
private def box27686_29_gram2092_right : Option (Grid 12) := box27686_29_gram2092_rightRows.map Grid.ofRows
private theorem box27686_29_gram2092_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2091_left 0 0 1 7 (-84480856542188) true = box27686_29_gram2092_right := by decide +kernel

private def box27686_29_gram2093_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2092_left.bind (run row27686Orientation.signs 32 0x735252b6b573b273b732b7a8b265b573b792ba328741b7a8b398b26598a3b573b792b265b573ba81b7818471874192a0a9409740b398b19898a392a390a3b1938193a273527391733270a940b398b794917498a390a38493a98397839873a05170515031a9409740981087a3a073807350735371a3419731403187a3914375a1a471a37143717031))).map Grid.toRows)
private def box27686_29_gram2093_run0 : Option (Grid 12) := box27686_29_gram2093_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2093_run0_eq : (box27686_29_gram2092_left.bind (run row27686Orientation.signs 32 0x735252b6b573b273b732b7a8b265b573b792ba328741b7a8b398b26598a3b573b792b265b573ba81b7818471874192a0a9409740b398b19898a392a390a3b1938193a273527391733270a940b398b794917498a390a38493a98397839873a05170515031a9409740981087a3a073807350735371a3419731403187a3914375a1a471a37143717031)) = box27686_29_gram2093_run0 := by decide +kernel

private def box27686_29_gram2093_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2093_run0.bind (run row27686Orientation.signs 32 0x735252b6b573b273b732b7a8b265b573b792ba328741b7a8b398b26598a3b573b792b265b573ba81b7818471874192a0a9409740b398b19898a392a390a3b1938193a27352739173))).map Grid.toRows)
private def box27686_29_gram2093_run32 : Option (Grid 12) := box27686_29_gram2093_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2093_run32_eq : (box27686_29_gram2093_run0.bind (run row27686Orientation.signs 32 0x735252b6b573b273b732b7a8b265b573b792ba328741b7a8b398b26598a3b573b792b265b573ba81b7818471874192a0a9409740b398b19898a392a390a3b1938193a27352739173)) = box27686_29_gram2093_run32 := by decide +kernel

private def box27686_29_gram2093_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2093_run32.bind (run row27686Orientation.signs 4 0x735252b6b573b273))).map Grid.toRows)
private def box27686_29_gram2093_run64 : Option (Grid 12) := box27686_29_gram2093_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2093_run64_eq : (box27686_29_gram2093_run32.bind (run row27686Orientation.signs 4 0x735252b6b573b273)) = box27686_29_gram2093_run64 := by decide +kernel

private theorem box27686_29_gram2093_run : box27686_29_gram2092_left.bind (run row27686Orientation.signs 68 0x735252b6b573b273b732b7a8b265b573b792ba328741b7a8b398b26598a3b573b792b265b573ba81b7818471874192a0a9409740b398b19898a392a390a3b1938193a273527391733270a940b398b794917498a390a38493a98397839873a05170515031a9409740981087a3a073807350735371a3419731403187a3914375a1a471a37143717031) = box27686_29_gram2093_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x735252b6b573b273b732b7a8b265b573b792ba328741b7a8b398b26598a3b573b792b265b573ba81b7818471874192a0a9409740b398b19898a392a390a3b1938193a273527391733270a940b398b794917498a390a38493a98397839873a05170515031a9409740981087a3a073807350735371a3419731403187a3914375a1a471a37143717031 box27686_29_gram2093_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x735252b6b573b273b732b7a8b265b573b792ba328741b7a8b398b26598a3b573b792b265b573ba81b7818471874192a0a9409740b398b19898a392a390a3b1938193a27352739173 box27686_29_gram2093_run32_eq (box27686_29_gram2093_run64_eq))

def box27686_29_gram2093 : Tree 12 := .close 68 0x735252b6b573b273b732b7a8b265b573b792ba328741b7a8b398b26598a3b573b792b265b573ba81b7818471874192a0a9409740b398b19898a392a390a3b1938193a273527391733270a940b398b794917498a390a38493a98397839873a05170515031a9409740981087a3a073807350735371a3419731403187a3914375a1a471a37143717031
private theorem box27686_29_gram2093_checked : box27686_29_gram2093.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2092_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2093_run (by decide +kernel)

private def box27686_29_gram2094_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2092_right.bind (run row27686Orientation.signs 25 0x70515031a940984087a3849384715371a3414031984084a7a67587a380a3a073507387a175a184a1a471a371637143717031))).map Grid.toRows)
private def box27686_29_gram2094_run0 : Option (Grid 12) := box27686_29_gram2094_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2094_run0_eq : (box27686_29_gram2092_right.bind (run row27686Orientation.signs 25 0x70515031a940984087a3849384715371a3414031984084a7a67587a380a3a073507387a175a184a1a471a371637143717031)) = box27686_29_gram2094_run0 := by decide +kernel

private theorem box27686_29_gram2094_run : box27686_29_gram2092_right.bind (run row27686Orientation.signs 25 0x70515031a940984087a3849384715371a3414031984084a7a67587a380a3a073507387a175a184a1a471a371637143717031) = box27686_29_gram2094_run0 :=
  box27686_29_gram2094_run0_eq

private def box27686_29_gram2094_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2094_run0 0 0 3 7 (27254938469181) false).map Grid.toRows)
private def box27686_29_gram2094_left : Option (Grid 12) := box27686_29_gram2094_leftRows.map Grid.ofRows
private theorem box27686_29_gram2094_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2094_run0 0 0 3 7 (27254938469181) false = box27686_29_gram2094_left := by decide +kernel

private def box27686_29_gram2094_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2094_run0 0 0 3 7 (27254938469181) true).map Grid.toRows)
private def box27686_29_gram2094_right : Option (Grid 12) := box27686_29_gram2094_rightRows.map Grid.ofRows
private theorem box27686_29_gram2094_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2094_run0 0 0 3 7 (27254938469181) true = box27686_29_gram2094_right := by decide +kernel

private def box27686_29_gram2095_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2094_left.bind (run row27686Orientation.signs 32 0x218661a52165a6936182826186b996b861a598a396a363529671a62186213270a94061a590a3a9839873a2738273527381732173a073a6537653635270518741a341503140313270a940974097a387a3849352738173a0735073914363728471a3715371437170313270))).map Grid.toRows)
private def box27686_29_gram2095_run0 : Option (Grid 12) := box27686_29_gram2095_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2095_run0_eq : (box27686_29_gram2094_left.bind (run row27686Orientation.signs 32 0x218661a52165a6936182826186b996b861a598a396a363529671a62186213270a94061a590a3a9839873a2738273527381732173a073a6537653635270518741a341503140313270a940974097a387a3849352738173a0735073914363728471a3715371437170313270)) = box27686_29_gram2095_run0 := by decide +kernel

private def box27686_29_gram2095_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2095_run0.bind (run row27686Orientation.signs 21 0x218661a52165a6936182826186b996b861a598a396a363529671a62186213270a94061a590a3a9839873))).map Grid.toRows)
private def box27686_29_gram2095_run32 : Option (Grid 12) := box27686_29_gram2095_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2095_run32_eq : (box27686_29_gram2095_run0.bind (run row27686Orientation.signs 21 0x218661a52165a6936182826186b996b861a598a396a363529671a62186213270a94061a590a3a9839873)) = box27686_29_gram2095_run32 := by decide +kernel

private theorem box27686_29_gram2095_run : box27686_29_gram2094_left.bind (run row27686Orientation.signs 53 0x218661a52165a6936182826186b996b861a598a396a363529671a62186213270a94061a590a3a9839873a2738273527381732173a073a6537653635270518741a341503140313270a940974097a387a3849352738173a0735073914363728471a3715371437170313270) = box27686_29_gram2095_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x218661a52165a6936182826186b996b861a598a396a363529671a62186213270a94061a590a3a9839873a2738273527381732173a073a6537653635270518741a341503140313270a940974097a387a3849352738173a0735073914363728471a3715371437170313270 box27686_29_gram2095_run0_eq (box27686_29_gram2095_run32_eq)

def box27686_29_gram2095 : Tree 12 := .close 53 0x218661a52165a6936182826186b996b861a598a396a363529671a62186213270a94061a590a3a9839873a2738273527381732173a073a6537653635270518741a341503140313270a940974097a387a3849352738173a0735073914363728471a3715371437170313270
private theorem box27686_29_gram2095_checked : box27686_29_gram2095.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2094_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2095_run (by decide +kernel)

private def box27686_29_gram2096_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2094_right.bind (run row27686Orientation.signs 32 0x529696759673769295629671957163b996b8b39861a598a37692a621862192a0a9409740914061a592a390a397839873a2738273527381732173a6536352874140313270a940974097a387a390a38493a98352738173a073914363728471a3715371437170313270))).map Grid.toRows)
private def box27686_29_gram2096_run0 : Option (Grid 12) := box27686_29_gram2096_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2096_run0_eq : (box27686_29_gram2094_right.bind (run row27686Orientation.signs 32 0x529696759673769295629671957163b996b8b39861a598a37692a621862192a0a9409740914061a592a390a397839873a2738273527381732173a6536352874140313270a940974097a387a390a38493a98352738173a073914363728471a3715371437170313270)) = box27686_29_gram2096_run0 := by decide +kernel

private def box27686_29_gram2096_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2096_run0.bind (run row27686Orientation.signs 20 0x529696759673769295629671957163b996b8b39861a598a37692a621862192a0a9409740914061a5))).map Grid.toRows)
private def box27686_29_gram2096_run32 : Option (Grid 12) := box27686_29_gram2096_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2096_run32_eq : (box27686_29_gram2096_run0.bind (run row27686Orientation.signs 20 0x529696759673769295629671957163b996b8b39861a598a37692a621862192a0a9409740914061a5)) = box27686_29_gram2096_run32 := by decide +kernel

private theorem box27686_29_gram2096_run : box27686_29_gram2094_right.bind (run row27686Orientation.signs 52 0x529696759673769295629671957163b996b8b39861a598a37692a621862192a0a9409740914061a592a390a397839873a2738273527381732173a6536352874140313270a940974097a387a390a38493a98352738173a073914363728471a3715371437170313270) = box27686_29_gram2096_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x529696759673769295629671957163b996b8b39861a598a37692a621862192a0a9409740914061a592a390a397839873a2738273527381732173a6536352874140313270a940974097a387a390a38493a98352738173a073914363728471a3715371437170313270 box27686_29_gram2096_run0_eq (box27686_29_gram2096_run32_eq)

def box27686_29_gram2096 : Tree 12 := .close 52 0x529696759673769295629671957163b996b8b39861a598a37692a621862192a0a9409740914061a592a390a397839873a2738273527381732173a6536352874140313270a940974097a387a390a38493a98352738173a073914363728471a3715371437170313270
private theorem box27686_29_gram2096_checked : box27686_29_gram2096.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2094_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2096_run (by decide +kernel)

def box27686_29_gram2094 : Tree 12 := .split 25 0x70515031a940984087a3849384715371a3414031984084a7a67587a380a3a073507387a175a184a1a471a371637143717031 3 7 (27254938469181) box27686_29_gram2095 box27686_29_gram2096
private theorem box27686_29_gram2094_checked : box27686_29_gram2094.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2092_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2094_run box27686_29_gram2094_left_eq box27686_29_gram2094_right_eq box27686_29_gram2095_checked box27686_29_gram2096_checked

def box27686_29_gram2092 : Tree 12 := .split 0 0x0 1 7 (-84480856542188) box27686_29_gram2093 box27686_29_gram2094
private theorem box27686_29_gram2092_checked : box27686_29_gram2092.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2091_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2092_run box27686_29_gram2092_left_eq box27686_29_gram2092_right_eq box27686_29_gram2093_checked box27686_29_gram2094_checked

private theorem box27686_29_gram2097_run : box27686_29_gram2091_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2091_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2091_right

private def box27686_29_gram2097_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2091_right 0 0 1 7 (-84480856542188) false).map Grid.toRows)
private def box27686_29_gram2097_left : Option (Grid 12) := box27686_29_gram2097_leftRows.map Grid.ofRows
private theorem box27686_29_gram2097_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2091_right 0 0 1 7 (-84480856542188) false = box27686_29_gram2097_left := by decide +kernel

private def box27686_29_gram2097_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2091_right 0 0 1 7 (-84480856542188) true).map Grid.toRows)
private def box27686_29_gram2097_right : Option (Grid 12) := box27686_29_gram2097_rightRows.map Grid.ofRows
private theorem box27686_29_gram2097_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2091_right 0 0 1 7 (-84480856542188) true = box27686_29_gram2097_right := by decide +kernel

private def box27686_29_gram2098_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2097_left.bind (run row27686Orientation.signs 13 0x98408073847184a787a3a34197314031914375a1a47143717031))).map Grid.toRows)
private def box27686_29_gram2098_run0 : Option (Grid 12) := box27686_29_gram2098_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2098_run0_eq : (box27686_29_gram2097_left.bind (run row27686Orientation.signs 13 0x98408073847184a787a3a34197314031914375a1a47143717031)) = box27686_29_gram2098_run0 := by decide +kernel

private theorem box27686_29_gram2098_run : box27686_29_gram2097_left.bind (run row27686Orientation.signs 13 0x98408073847184a787a3a34197314031914375a1a47143717031) = box27686_29_gram2098_run0 :=
  box27686_29_gram2098_run0_eq

private def box27686_29_gram2098_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2098_run0 0 0 3 7 (27254938469181) false).map Grid.toRows)
private def box27686_29_gram2098_left : Option (Grid 12) := box27686_29_gram2098_leftRows.map Grid.ofRows
private theorem box27686_29_gram2098_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2098_run0 0 0 3 7 (27254938469181) false = box27686_29_gram2098_left := by decide +kernel

private def box27686_29_gram2098_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2098_run0 0 0 3 7 (27254938469181) true).map Grid.toRows)
private def box27686_29_gram2098_right : Option (Grid 12) := box27686_29_gram2098_rightRows.map Grid.ofRows
private theorem box27686_29_gram2098_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2098_run0 0 0 3 7 (27254938469181) true = box27686_29_gram2098_right := by decide +kernel

private def box27686_29_gram2099_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2098_left.bind (run row27686Orientation.signs 32 0xb7a8b2a8b1a5b265b573ba92b792b7a8b265b573ba92b792b7a8b265b573ba92b792b265b573b792b265b5738273b792b2658193b573b79292a0b265b573b7839140b39887939873a940974090a3a940b79497a387a392a390a3a9839873a2735273a073a34140313270a940974087a32173a073a3715371437170313270))).map Grid.toRows)
private def box27686_29_gram2099_run0 : Option (Grid 12) := box27686_29_gram2099_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2099_run0_eq : (box27686_29_gram2098_left.bind (run row27686Orientation.signs 32 0xb7a8b2a8b1a5b265b573ba92b792b7a8b265b573ba92b792b7a8b265b573ba92b792b265b573b792b265b5738273b792b2658193b573b79292a0b265b573b7839140b39887939873a940974090a3a940b79497a387a392a390a3a9839873a2735273a073a34140313270a940974087a32173a073a3715371437170313270)) = box27686_29_gram2099_run0 := by decide +kernel

private def box27686_29_gram2099_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2099_run0.bind (run row27686Orientation.signs 31 0xb7a8b2a8b1a5b265b573ba92b792b7a8b265b573ba92b792b7a8b265b573ba92b792b265b573b792b265b5738273b792b2658193b573b79292a0b265b573))).map Grid.toRows)
private def box27686_29_gram2099_run32 : Option (Grid 12) := box27686_29_gram2099_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2099_run32_eq : (box27686_29_gram2099_run0.bind (run row27686Orientation.signs 31 0xb7a8b2a8b1a5b265b573ba92b792b7a8b265b573ba92b792b7a8b265b573ba92b792b265b573b792b265b5738273b792b2658193b573b79292a0b265b573)) = box27686_29_gram2099_run32 := by decide +kernel

private theorem box27686_29_gram2099_run : box27686_29_gram2098_left.bind (run row27686Orientation.signs 63 0xb7a8b2a8b1a5b265b573ba92b792b7a8b265b573ba92b792b7a8b265b573ba92b792b265b573b792b265b5738273b792b2658193b573b79292a0b265b573b7839140b39887939873a940974090a3a940b79497a387a392a390a3a9839873a2735273a073a34140313270a940974087a32173a073a3715371437170313270) = box27686_29_gram2099_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0xb7a8b2a8b1a5b265b573ba92b792b7a8b265b573ba92b792b7a8b265b573ba92b792b265b573b792b265b5738273b792b2658193b573b79292a0b265b573b7839140b39887939873a940974090a3a940b79497a387a392a390a3a9839873a2735273a073a34140313270a940974087a32173a073a3715371437170313270 box27686_29_gram2099_run0_eq (box27686_29_gram2099_run32_eq)

private def box27686_29_gram2099_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2099_run32 0 0 1 10 (136203488554297) false).map Grid.toRows)
private def box27686_29_gram2099_left : Option (Grid 12) := box27686_29_gram2099_leftRows.map Grid.ofRows
private theorem box27686_29_gram2099_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2099_run32 0 0 1 10 (136203488554297) false = box27686_29_gram2099_left := by decide +kernel

private def box27686_29_gram2099_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2099_run32 0 0 1 10 (136203488554297) true).map Grid.toRows)
private def box27686_29_gram2099_right : Option (Grid 12) := box27686_29_gram2099_rightRows.map Grid.ofRows
private theorem box27686_29_gram2099_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2099_run32 0 0 1 10 (136203488554297) true = box27686_29_gram2099_right := by decide +kernel

private def box27686_29_gram2100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2099_left.bind (run row27686Orientation.signs 21 0xb1626152b132b281327121b8b2a8b398b198b175b265917498a397a382a3a983b5735273b73275a1a371))).map Grid.toRows)
private def box27686_29_gram2100_run0 : Option (Grid 12) := box27686_29_gram2100_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2100_run0_eq : (box27686_29_gram2099_left.bind (run row27686Orientation.signs 21 0xb1626152b132b281327121b8b2a8b398b198b175b265917498a397a382a3a983b5735273b73275a1a371)) = box27686_29_gram2100_run0 := by decide +kernel

private theorem box27686_29_gram2100_run : box27686_29_gram2099_left.bind (run row27686Orientation.signs 21 0xb1626152b132b281327121b8b2a8b398b198b175b265917498a397a382a3a983b5735273b73275a1a371) = box27686_29_gram2100_run0 :=
  box27686_29_gram2100_run0_eq

def box27686_29_gram2100 : Tree 12 := .close 21 0xb1626152b132b281327121b8b2a8b398b198b175b265917498a397a382a3a983b5735273b73275a1a371
private theorem box27686_29_gram2100_checked : box27686_29_gram2100.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2099_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2100_run (by decide +kernel)

private def box27686_29_gram2101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2099_right.bind (run row27686Orientation.signs 14 0xb753b562b732b281537182b9b19852b6b175b265b5735273b73275a1))).map Grid.toRows)
private def box27686_29_gram2101_run0 : Option (Grid 12) := box27686_29_gram2101_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2101_run0_eq : (box27686_29_gram2099_right.bind (run row27686Orientation.signs 14 0xb753b562b732b281537182b9b19852b6b175b265b5735273b73275a1)) = box27686_29_gram2101_run0 := by decide +kernel

private theorem box27686_29_gram2101_run : box27686_29_gram2099_right.bind (run row27686Orientation.signs 14 0xb753b562b732b281537182b9b19852b6b175b265b5735273b73275a1) = box27686_29_gram2101_run0 :=
  box27686_29_gram2101_run0_eq

def box27686_29_gram2101 : Tree 12 := .close 14 0xb753b562b732b281537182b9b19852b6b175b265b5735273b73275a1
private theorem box27686_29_gram2101_checked : box27686_29_gram2101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2099_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2101_run (by decide +kernel)

def box27686_29_gram2099 : Tree 12 := .split 63 0xb7a8b2a8b1a5b265b573ba92b792b7a8b265b573ba92b792b7a8b265b573ba92b792b265b573b792b265b5738273b792b2658193b573b79292a0b265b573b7839140b39887939873a940974090a3a940b79497a387a392a390a3a9839873a2735273a073a34140313270a940974087a32173a073a3715371437170313270 1 10 (136203488554297) box27686_29_gram2100 box27686_29_gram2101
private theorem box27686_29_gram2099_checked : box27686_29_gram2099.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2098_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2099_run box27686_29_gram2099_left_eq box27686_29_gram2099_right_eq box27686_29_gram2100_checked box27686_29_gram2101_checked

private def box27686_29_gram2102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2098_right.bind (run row27686Orientation.signs 32 0xb753b562b732b28182b9b2a8b19852b6b175b265ba73b573b732b7a8b2a8b1a5b2658793b5738273ba92b792a9409740b7a8b265b573ba92b792b398b26590a3879381939873b573b79292a0a94097409140b265b573b783b398b79490a3879397839873a940974087a392a390a3a983a27352732173a073a34140313270a940a0739143a371537143717031))).map Grid.toRows)
private def box27686_29_gram2102_run0 : Option (Grid 12) := box27686_29_gram2102_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2102_run0_eq : (box27686_29_gram2098_right.bind (run row27686Orientation.signs 32 0xb753b562b732b28182b9b2a8b19852b6b175b265ba73b573b732b7a8b2a8b1a5b2658793b5738273ba92b792a9409740b7a8b265b573ba92b792b398b26590a3879381939873b573b79292a0a94097409140b265b573b783b398b79490a3879397839873a940974087a392a390a3a983a27352732173a073a34140313270a940a0739143a371537143717031)) = box27686_29_gram2102_run0 := by decide +kernel

private def box27686_29_gram2102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2102_run0.bind (run row27686Orientation.signs 32 0xb753b562b732b28182b9b2a8b19852b6b175b265ba73b573b732b7a8b2a8b1a5b2658793b5738273ba92b792a9409740b7a8b265b573ba92b792b398b26590a3879381939873b573b79292a0))).map Grid.toRows)
private def box27686_29_gram2102_run32 : Option (Grid 12) := box27686_29_gram2102_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2102_run32_eq : (box27686_29_gram2102_run0.bind (run row27686Orientation.signs 32 0xb753b562b732b28182b9b2a8b19852b6b175b265ba73b573b732b7a8b2a8b1a5b2658793b5738273ba92b792a9409740b7a8b265b573ba92b792b398b26590a3879381939873b573b79292a0)) = box27686_29_gram2102_run32 := by decide +kernel

private def box27686_29_gram2102_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2102_run32.bind (run row27686Orientation.signs 6 0xb753b562b732b28182b9b2a8))).map Grid.toRows)
private def box27686_29_gram2102_run64 : Option (Grid 12) := box27686_29_gram2102_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2102_run64_eq : (box27686_29_gram2102_run32.bind (run row27686Orientation.signs 6 0xb753b562b732b28182b9b2a8)) = box27686_29_gram2102_run64 := by decide +kernel

private theorem box27686_29_gram2102_run : box27686_29_gram2098_right.bind (run row27686Orientation.signs 70 0xb753b562b732b28182b9b2a8b19852b6b175b265ba73b573b732b7a8b2a8b1a5b2658793b5738273ba92b792a9409740b7a8b265b573ba92b792b398b26590a3879381939873b573b79292a0a94097409140b265b573b783b398b79490a3879397839873a940974087a392a390a3a983a27352732173a073a34140313270a940a0739143a371537143717031) = box27686_29_gram2102_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0xb753b562b732b28182b9b2a8b19852b6b175b265ba73b573b732b7a8b2a8b1a5b2658793b5738273ba92b792a9409740b7a8b265b573ba92b792b398b26590a3879381939873b573b79292a0a94097409140b265b573b783b398b79490a3879397839873a940974087a392a390a3a983a27352732173a073a34140313270a940a0739143a371537143717031 box27686_29_gram2102_run0_eq (run_from_eq row27686Orientation.signs 32 6 0xb753b562b732b28182b9b2a8b19852b6b175b265ba73b573b732b7a8b2a8b1a5b2658793b5738273ba92b792a9409740b7a8b265b573ba92b792b398b26590a3879381939873b573b79292a0 box27686_29_gram2102_run32_eq (box27686_29_gram2102_run64_eq))

def box27686_29_gram2102 : Tree 12 := .close 70 0xb753b562b732b28182b9b2a8b19852b6b175b265ba73b573b732b7a8b2a8b1a5b2658793b5738273ba92b792a9409740b7a8b265b573ba92b792b398b26590a3879381939873b573b79292a0a94097409140b265b573b783b398b79490a3879397839873a940974087a392a390a3a983a27352732173a073a34140313270a940a0739143a371537143717031
private theorem box27686_29_gram2102_checked : box27686_29_gram2102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2098_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2102_run (by decide +kernel)

def box27686_29_gram2098 : Tree 12 := .split 13 0x98408073847184a787a3a34197314031914375a1a47143717031 3 7 (27254938469181) box27686_29_gram2099 box27686_29_gram2102
private theorem box27686_29_gram2098_checked : box27686_29_gram2098.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2097_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2098_run box27686_29_gram2098_left_eq box27686_29_gram2098_right_eq box27686_29_gram2099_checked box27686_29_gram2102_checked

private def box27686_29_gram2103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2097_right.bind (run row27686Orientation.signs 7 0x87a3a341403175a1a47143717031))).map Grid.toRows)
private def box27686_29_gram2103_run0 : Option (Grid 12) := box27686_29_gram2103_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2103_run0_eq : (box27686_29_gram2097_right.bind (run row27686Orientation.signs 7 0x87a3a341403175a1a47143717031)) = box27686_29_gram2103_run0 := by decide +kernel

private theorem box27686_29_gram2103_run : box27686_29_gram2097_right.bind (run row27686Orientation.signs 7 0x87a3a341403175a1a47143717031) = box27686_29_gram2103_run0 :=
  box27686_29_gram2103_run0_eq

private def box27686_29_gram2103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2103_run0 0 0 3 7 (27254938469181) false).map Grid.toRows)
private def box27686_29_gram2103_left : Option (Grid 12) := box27686_29_gram2103_leftRows.map Grid.ofRows
private theorem box27686_29_gram2103_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2103_run0 0 0 3 7 (27254938469181) false = box27686_29_gram2103_left := by decide +kernel

private def box27686_29_gram2103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2103_run0 0 0 3 7 (27254938469181) true).map Grid.toRows)
private def box27686_29_gram2103_right : Option (Grid 12) := box27686_29_gram2103_rightRows.map Grid.ofRows
private theorem box27686_29_gram2103_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2103_run0 0 0 3 7 (27254938469181) true = box27686_29_gram2103_right := by decide +kernel

private def box27686_29_gram2104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2103_left.bind (run row27686Orientation.signs 32 0x86b99671762161a5a62161a5a62161a5a62161a5a62161a598739731a621a94098409740914061a587a390a38493a273827321738073a653765363528471a341973140313270a940984084a787a35273a073807391436372a3715371437170313270))).map Grid.toRows)
private def box27686_29_gram2104_run0 : Option (Grid 12) := box27686_29_gram2104_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2104_run0_eq : (box27686_29_gram2103_left.bind (run row27686Orientation.signs 32 0x86b99671762161a5a62161a5a62161a5a62161a5a62161a598739731a621a94098409740914061a587a390a38493a273827321738073a653765363528471a341973140313270a940984084a787a35273a073807391436372a3715371437170313270)) = box27686_29_gram2104_run0 := by decide +kernel

private def box27686_29_gram2104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2104_run0.bind (run row27686Orientation.signs 17 0x86b99671762161a5a62161a5a62161a5a62161a5a62161a598739731a621a9409840))).map Grid.toRows)
private def box27686_29_gram2104_run32 : Option (Grid 12) := box27686_29_gram2104_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2104_run32_eq : (box27686_29_gram2104_run0.bind (run row27686Orientation.signs 17 0x86b99671762161a5a62161a5a62161a5a62161a5a62161a598739731a621a9409840)) = box27686_29_gram2104_run32 := by decide +kernel

private theorem box27686_29_gram2104_run : box27686_29_gram2103_left.bind (run row27686Orientation.signs 49 0x86b99671762161a5a62161a5a62161a5a62161a5a62161a598739731a621a94098409740914061a587a390a38493a273827321738073a653765363528471a341973140313270a940984084a787a35273a073807391436372a3715371437170313270) = box27686_29_gram2104_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x86b99671762161a5a62161a5a62161a5a62161a5a62161a598739731a621a94098409740914061a587a390a38493a273827321738073a653765363528471a341973140313270a940984084a787a35273a073807391436372a3715371437170313270 box27686_29_gram2104_run0_eq (box27686_29_gram2104_run32_eq)

private def box27686_29_gram2104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2104_run32 0 0 1 10 (136203488554297) false).map Grid.toRows)
private def box27686_29_gram2104_left : Option (Grid 12) := box27686_29_gram2104_leftRows.map Grid.ofRows
private theorem box27686_29_gram2104_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2104_run32 0 0 1 10 (136203488554297) false = box27686_29_gram2104_left := by decide +kernel

private def box27686_29_gram2104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2104_run32 0 0 1 10 (136203488554297) true).map Grid.toRows)
private def box27686_29_gram2104_right : Option (Grid 12) := box27686_29_gram2104_rightRows.map Grid.ofRows
private theorem box27686_29_gram2104_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2104_run32 0 0 1 10 (136203488554297) true = box27686_29_gram2104_right := by decide +kernel

private def box27686_29_gram2105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2104_left.bind (run row27686Orientation.signs 29 0x826186b996b898b661a59873827381739671a6218621762182709740914061a597a387a390a380a3a983a273a073807387a1a3718261a341a621))).map Grid.toRows)
private def box27686_29_gram2105_run0 : Option (Grid 12) := box27686_29_gram2105_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2105_run0_eq : (box27686_29_gram2104_left.bind (run row27686Orientation.signs 29 0x826186b996b898b661a59873827381739671a6218621762182709740914061a597a387a390a380a3a983a273a073807387a1a3718261a341a621)) = box27686_29_gram2105_run0 := by decide +kernel

private theorem box27686_29_gram2105_run : box27686_29_gram2104_left.bind (run row27686Orientation.signs 29 0x826186b996b898b661a59873827381739671a6218621762182709740914061a597a387a390a380a3a983a273a073807387a1a3718261a341a621) = box27686_29_gram2105_run0 :=
  box27686_29_gram2105_run0_eq

def box27686_29_gram2105 : Tree 12 := .close 29 0x826186b996b898b661a59873827381739671a6218621762182709740914061a597a387a390a380a3a983a273a073807387a1a3718261a341a621
private theorem box27686_29_gram2105_checked : box27686_29_gram2105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2104_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2105_run (by decide +kernel)

private def box27686_29_gram2106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2104_right.bind (run row27686Orientation.signs 32 0x409884a798b68732967182618621762186b996b861a5987382738173807387a196718261a621862176219740914061a587a390a3a273817387a182a1a341a621))).map Grid.toRows)
private def box27686_29_gram2106_run0 : Option (Grid 12) := box27686_29_gram2106_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2106_run0_eq : (box27686_29_gram2104_right.bind (run row27686Orientation.signs 32 0x409884a798b68732967182618621762186b996b861a5987382738173807387a196718261a621862176219740914061a587a390a3a273817387a182a1a341a621)) = box27686_29_gram2106_run0 := by decide +kernel

private theorem box27686_29_gram2106_run : box27686_29_gram2104_right.bind (run row27686Orientation.signs 32 0x409884a798b68732967182618621762186b996b861a5987382738173807387a196718261a621862176219740914061a587a390a3a273817387a182a1a341a621) = box27686_29_gram2106_run0 :=
  box27686_29_gram2106_run0_eq

def box27686_29_gram2106 : Tree 12 := .close 32 0x409884a798b68732967182618621762186b996b861a5987382738173807387a196718261a621862176219740914061a587a390a3a273817387a182a1a341a621
private theorem box27686_29_gram2106_checked : box27686_29_gram2106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2104_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2106_run (by decide +kernel)

def box27686_29_gram2104 : Tree 12 := .split 49 0x86b99671762161a5a62161a5a62161a5a62161a5a62161a598739731a621a94098409740914061a587a390a38493a273827321738073a653765363528471a341973140313270a940984084a787a35273a073807391436372a3715371437170313270 1 10 (136203488554297) box27686_29_gram2105 box27686_29_gram2106
private theorem box27686_29_gram2104_checked : box27686_29_gram2104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2103_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2104_run box27686_29_gram2104_left_eq box27686_29_gram2104_right_eq box27686_29_gram2105_checked box27686_29_gram2106_checked

private def box27686_29_gram2107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2103_right.bind (run row27686Orientation.signs 32 0x869196717621974086b996b898b661a58621914086b996b896718261a6218621762186b961a590a3819398739671a6217621914061a576929671a621a940974061a592a390a3a98382a19731a62192a0a940984061a5a273827321738073a6537653635284714031327084a787a35273a07391436372a3715371437170313270))).map Grid.toRows)
private def box27686_29_gram2107_run0 : Option (Grid 12) := box27686_29_gram2107_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2107_run0_eq : (box27686_29_gram2103_right.bind (run row27686Orientation.signs 32 0x869196717621974086b996b898b661a58621914086b996b896718261a6218621762186b961a590a3819398739671a6217621914061a576929671a621a940974061a592a390a3a98382a19731a62192a0a940984061a5a273827321738073a6537653635284714031327084a787a35273a07391436372a3715371437170313270)) = box27686_29_gram2107_run0 := by decide +kernel

private def box27686_29_gram2107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2107_run0.bind (run row27686Orientation.signs 32 0x869196717621974086b996b898b661a58621914086b996b896718261a6218621762186b961a590a3819398739671a6217621914061a576929671a621a9409740))).map Grid.toRows)
private def box27686_29_gram2107_run32 : Option (Grid 12) := box27686_29_gram2107_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2107_run32_eq : (box27686_29_gram2107_run0.bind (run row27686Orientation.signs 32 0x869196717621974086b996b898b661a58621914086b996b896718261a6218621762186b961a590a3819398739671a6217621914061a576929671a621a9409740)) = box27686_29_gram2107_run32 := by decide +kernel

private theorem box27686_29_gram2107_run : box27686_29_gram2103_right.bind (run row27686Orientation.signs 64 0x869196717621974086b996b898b661a58621914086b996b896718261a6218621762186b961a590a3819398739671a6217621914061a576929671a621a940974061a592a390a3a98382a19731a62192a0a940984061a5a273827321738073a6537653635284714031327084a787a35273a07391436372a3715371437170313270) = box27686_29_gram2107_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x869196717621974086b996b898b661a58621914086b996b896718261a6218621762186b961a590a3819398739671a6217621914061a576929671a621a940974061a592a390a3a98382a19731a62192a0a940984061a5a273827321738073a6537653635284714031327084a787a35273a07391436372a3715371437170313270 box27686_29_gram2107_run0_eq (box27686_29_gram2107_run32_eq)

def box27686_29_gram2107 : Tree 12 := .close 64 0x869196717621974086b996b898b661a58621914086b996b896718261a6218621762186b961a590a3819398739671a6217621914061a576929671a621a940974061a592a390a3a98382a19731a62192a0a940984061a5a273827321738073a6537653635284714031327084a787a35273a07391436372a3715371437170313270
private theorem box27686_29_gram2107_checked : box27686_29_gram2107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2103_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2107_run (by decide +kernel)

def box27686_29_gram2103 : Tree 12 := .split 7 0x87a3a341403175a1a47143717031 3 7 (27254938469181) box27686_29_gram2104 box27686_29_gram2107
private theorem box27686_29_gram2103_checked : box27686_29_gram2103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2097_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2103_run box27686_29_gram2103_left_eq box27686_29_gram2103_right_eq box27686_29_gram2104_checked box27686_29_gram2107_checked

def box27686_29_gram2097 : Tree 12 := .split 0 0x0 1 7 (-84480856542188) box27686_29_gram2098 box27686_29_gram2103
private theorem box27686_29_gram2097_checked : box27686_29_gram2097.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2091_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2097_run box27686_29_gram2097_left_eq box27686_29_gram2097_right_eq box27686_29_gram2098_checked box27686_29_gram2103_checked

def box27686_29_gram2091 : Tree 12 := .split 2 0x92303270 1 10 (130578416770589) box27686_29_gram2092 box27686_29_gram2097
theorem box27686_29_gram2091_checked : box27686_29_gram2091.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2090_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2091_run box27686_29_gram2091_left_eq box27686_29_gram2091_right_eq box27686_29_gram2092_checked box27686_29_gram2097_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
