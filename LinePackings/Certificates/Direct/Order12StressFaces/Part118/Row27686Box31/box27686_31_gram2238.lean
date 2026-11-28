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
private theorem box27686_31_gram2238_run : box27686_31_gram2237_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2237_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2237_left

private def box27686_31_gram2238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2237_left 0 0 1 7 (-41300402572187) false).map Grid.toRows)
private def box27686_31_gram2238_left : Option (Grid 12) := box27686_31_gram2238_leftRows.map Grid.ofRows
private theorem box27686_31_gram2238_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2237_left 0 0 1 7 (-41300402572187) false = box27686_31_gram2238_left := by decide +kernel

private def box27686_31_gram2238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2237_left 0 0 1 7 (-41300402572187) true).map Grid.toRows)
private def box27686_31_gram2238_right : Option (Grid 12) := box27686_31_gram2238_rightRows.map Grid.ofRows
private theorem box27686_31_gram2238_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2237_left 0 0 1 7 (-41300402572187) true = box27686_31_gram2238_right := by decide +kernel

private def box27686_31_gram2239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2238_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_31_gram2239_run0 : Option (Grid 12) := box27686_31_gram2239_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2239_run0_eq : (box27686_31_gram2238_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_31_gram2239_run0 := by decide +kernel

private theorem box27686_31_gram2239_run : box27686_31_gram2238_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_31_gram2239_run0 :=
  box27686_31_gram2239_run0_eq

private def box27686_31_gram2239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2239_run0 0 0 3 7 (98393156724221) false).map Grid.toRows)
private def box27686_31_gram2239_left : Option (Grid 12) := box27686_31_gram2239_leftRows.map Grid.ofRows
private theorem box27686_31_gram2239_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2239_run0 0 0 3 7 (98393156724221) false = box27686_31_gram2239_left := by decide +kernel

private def box27686_31_gram2239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2239_run0 0 0 3 7 (98393156724221) true).map Grid.toRows)
private def box27686_31_gram2239_right : Option (Grid 12) := box27686_31_gram2239_rightRows.map Grid.ofRows
private theorem box27686_31_gram2239_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2239_run0 0 0 3 7 (98393156724221) true = box27686_31_gram2239_right := by decide +kernel

private def box27686_31_gram2240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2239_left.bind (run row27686Orientation.signs 3 0x327021737031))).map Grid.toRows)
private def box27686_31_gram2240_run0 : Option (Grid 12) := box27686_31_gram2240_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2240_run0_eq : (box27686_31_gram2239_left.bind (run row27686Orientation.signs 3 0x327021737031)) = box27686_31_gram2240_run0 := by decide +kernel

private theorem box27686_31_gram2240_run : box27686_31_gram2239_left.bind (run row27686Orientation.signs 3 0x327021737031) = box27686_31_gram2240_run0 :=
  box27686_31_gram2240_run0_eq

private def box27686_31_gram2240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2240_run0 0 0 1 10 (103255660246078) false).map Grid.toRows)
private def box27686_31_gram2240_left : Option (Grid 12) := box27686_31_gram2240_leftRows.map Grid.ofRows
private theorem box27686_31_gram2240_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2240_run0 0 0 1 10 (103255660246078) false = box27686_31_gram2240_left := by decide +kernel

private def box27686_31_gram2240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2240_run0 0 0 1 10 (103255660246078) true).map Grid.toRows)
private def box27686_31_gram2240_right : Option (Grid 12) := box27686_31_gram2240_rightRows.map Grid.ofRows
private theorem box27686_31_gram2240_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2240_run0 0 0 1 10 (103255660246078) true = box27686_31_gram2240_right := by decide +kernel

private def box27686_31_gram2241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2240_left.bind (run row27686Orientation.signs 18 0x63727653637276536372984052735371403184a043a7a073807387a175a184a1a471a371))).map Grid.toRows)
private def box27686_31_gram2241_run0 : Option (Grid 12) := box27686_31_gram2241_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2241_run0_eq : (box27686_31_gram2240_left.bind (run row27686Orientation.signs 18 0x63727653637276536372984052735371403184a043a7a073807387a175a184a1a471a371)) = box27686_31_gram2241_run0 := by decide +kernel

private theorem box27686_31_gram2241_run : box27686_31_gram2240_left.bind (run row27686Orientation.signs 18 0x63727653637276536372984052735371403184a043a7a073807387a175a184a1a471a371) = box27686_31_gram2241_run0 :=
  box27686_31_gram2241_run0_eq

private def box27686_31_gram2241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2241_run0 0 0 1 7 (-46737551794285) false).map Grid.toRows)
private def box27686_31_gram2241_left : Option (Grid 12) := box27686_31_gram2241_leftRows.map Grid.ofRows
private theorem box27686_31_gram2241_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2241_run0 0 0 1 7 (-46737551794285) false = box27686_31_gram2241_left := by decide +kernel

private def box27686_31_gram2241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2241_run0 0 0 1 7 (-46737551794285) true).map Grid.toRows)
private def box27686_31_gram2241_right : Option (Grid 12) := box27686_31_gram2241_rightRows.map Grid.ofRows
private theorem box27686_31_gram2241_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2241_run0 0 0 1 7 (-46737551794285) true = box27686_31_gram2241_right := by decide +kernel

private def box27686_31_gram2242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2241_left.bind (run row27686Orientation.signs 32 0x409898b6967586759783857380739753984390438571537195414031762184a021a061a5a675617587a38193a2736173a07391436352763275a154a1a471a3716371437132717031))).map Grid.toRows)
private def box27686_31_gram2242_run0 : Option (Grid 12) := box27686_31_gram2242_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2242_run0_eq : (box27686_31_gram2241_left.bind (run row27686Orientation.signs 32 0x409898b6967586759783857380739753984390438571537195414031762184a021a061a5a675617587a38193a2736173a07391436352763275a154a1a471a3716371437132717031)) = box27686_31_gram2242_run0 := by decide +kernel

private def box27686_31_gram2242_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2242_run0.bind (run row27686Orientation.signs 4 0x409898b696758675))).map Grid.toRows)
private def box27686_31_gram2242_run32 : Option (Grid 12) := box27686_31_gram2242_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2242_run32_eq : (box27686_31_gram2242_run0.bind (run row27686Orientation.signs 4 0x409898b696758675)) = box27686_31_gram2242_run32 := by decide +kernel

private theorem box27686_31_gram2242_run : box27686_31_gram2241_left.bind (run row27686Orientation.signs 36 0x409898b6967586759783857380739753984390438571537195414031762184a021a061a5a675617587a38193a2736173a07391436352763275a154a1a471a3716371437132717031) = box27686_31_gram2242_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x409898b6967586759783857380739753984390438571537195414031762184a021a061a5a675617587a38193a2736173a07391436352763275a154a1a471a3716371437132717031 box27686_31_gram2242_run0_eq (box27686_31_gram2242_run32_eq)

def box27686_31_gram2242 : Tree 12 := .close 36 0x409898b6967586759783857380739753984390438571537195414031762184a021a061a5a675617587a38193a2736173a07391436352763275a154a1a471a3716371437132717031
private theorem box27686_31_gram2242_checked : box27686_31_gram2242.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2241_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2242_run (by decide +kernel)

private def box27686_31_gram2243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2241_right.bind (run row27686Orientation.signs 32 0x826186b996b8967561758193978386738273817321739753984391436352763263715371954184a032a06370327043a761a5a675607587a35273a07380735073a6539143a072607275a154a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_31_gram2243_run0 : Option (Grid 12) := box27686_31_gram2243_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2243_run0_eq : (box27686_31_gram2241_right.bind (run row27686Orientation.signs 32 0x826186b996b8967561758193978386738273817321739753984391436352763263715371954184a032a06370327043a761a5a675607587a35273a07380735073a6539143a072607275a154a1a4715471a371537143717031)) = box27686_31_gram2243_run0 := by decide +kernel

private def box27686_31_gram2243_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2243_run0.bind (run row27686Orientation.signs 12 0x826186b996b8967561758193978386738273817321739753))).map Grid.toRows)
private def box27686_31_gram2243_run32 : Option (Grid 12) := box27686_31_gram2243_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2243_run32_eq : (box27686_31_gram2243_run0.bind (run row27686Orientation.signs 12 0x826186b996b8967561758193978386738273817321739753)) = box27686_31_gram2243_run32 := by decide +kernel

private theorem box27686_31_gram2243_run : box27686_31_gram2241_right.bind (run row27686Orientation.signs 44 0x826186b996b8967561758193978386738273817321739753984391436352763263715371954184a032a06370327043a761a5a675607587a35273a07380735073a6539143a072607275a154a1a4715471a371537143717031) = box27686_31_gram2243_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x826186b996b8967561758193978386738273817321739753984391436352763263715371954184a032a06370327043a761a5a675607587a35273a07380735073a6539143a072607275a154a1a4715471a371537143717031 box27686_31_gram2243_run0_eq (box27686_31_gram2243_run32_eq)

def box27686_31_gram2243 : Tree 12 := .close 44 0x826186b996b8967561758193978386738273817321739753984391436352763263715371954184a032a06370327043a761a5a675607587a35273a07380735073a6539143a072607275a154a1a4715471a371537143717031
private theorem box27686_31_gram2243_checked : box27686_31_gram2243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2241_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2243_run (by decide +kernel)

def box27686_31_gram2241 : Tree 12 := .split 18 0x63727653637276536372984052735371403184a043a7a073807387a175a184a1a471a371 1 7 (-46737551794285) box27686_31_gram2242 box27686_31_gram2243
private theorem box27686_31_gram2241_checked : box27686_31_gram2241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2240_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2241_run box27686_31_gram2241_left_eq box27686_31_gram2241_right_eq box27686_31_gram2242_checked box27686_31_gram2243_checked

private def box27686_31_gram2244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2240_right.bind (run row27686Orientation.signs 22 0x63727653637298407653637284a08493a27352738073765363725371403132a043a787a3a07375a1a471a371))).map Grid.toRows)
private def box27686_31_gram2244_run0 : Option (Grid 12) := box27686_31_gram2244_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2244_run0_eq : (box27686_31_gram2240_right.bind (run row27686Orientation.signs 22 0x63727653637298407653637284a08493a27352738073765363725371403132a043a787a3a07375a1a471a371)) = box27686_31_gram2244_run0 := by decide +kernel

private theorem box27686_31_gram2244_run : box27686_31_gram2240_right.bind (run row27686Orientation.signs 22 0x63727653637298407653637284a08493a27352738073765363725371403132a043a787a3a07375a1a471a371) = box27686_31_gram2244_run0 :=
  box27686_31_gram2244_run0_eq

private def box27686_31_gram2244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2244_run0 0 0 1 7 (-46737551794285) false).map Grid.toRows)
private def box27686_31_gram2244_left : Option (Grid 12) := box27686_31_gram2244_leftRows.map Grid.ofRows
private theorem box27686_31_gram2244_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2244_run0 0 0 1 7 (-46737551794285) false = box27686_31_gram2244_left := by decide +kernel

private def box27686_31_gram2244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2244_run0 0 0 1 7 (-46737551794285) true).map Grid.toRows)
private def box27686_31_gram2244_right : Option (Grid 12) := box27686_31_gram2244_rightRows.map Grid.ofRows
private theorem box27686_31_gram2244_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2244_run0 0 0 1 7 (-46737551794285) true = box27686_31_gram2244_right := by decide +kernel

private def box27686_31_gram2245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2244_left.bind (run row27686Orientation.signs 32 0x86b996b8967586759783867385739753984387a18571637153719541762184a021a043a761a5a67587a38193a0738073a6539143a072635275a154a1a471a3715371437132717031))).map Grid.toRows)
private def box27686_31_gram2245_run0 : Option (Grid 12) := box27686_31_gram2245_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2245_run0_eq : (box27686_31_gram2244_left.bind (run row27686Orientation.signs 32 0x86b996b8967586759783867385739753984387a18571637153719541762184a021a043a761a5a67587a38193a0738073a6539143a072635275a154a1a471a3715371437132717031)) = box27686_31_gram2245_run0 := by decide +kernel

private def box27686_31_gram2245_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2245_run0.bind (run row27686Orientation.signs 4 0x86b996b896758675))).map Grid.toRows)
private def box27686_31_gram2245_run32 : Option (Grid 12) := box27686_31_gram2245_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2245_run32_eq : (box27686_31_gram2245_run0.bind (run row27686Orientation.signs 4 0x86b996b896758675)) = box27686_31_gram2245_run32 := by decide +kernel

private theorem box27686_31_gram2245_run : box27686_31_gram2244_left.bind (run row27686Orientation.signs 36 0x86b996b8967586759783867385739753984387a18571637153719541762184a021a043a761a5a67587a38193a0738073a6539143a072635275a154a1a471a3715371437132717031) = box27686_31_gram2245_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x86b996b8967586759783867385739753984387a18571637153719541762184a021a043a761a5a67587a38193a0738073a6539143a072635275a154a1a471a3715371437132717031 box27686_31_gram2245_run0_eq (box27686_31_gram2245_run32_eq)

def box27686_31_gram2245 : Tree 12 := .close 36 0x86b996b8967586759783867385739753984387a18571637153719541762184a021a043a761a5a67587a38193a0738073a6539143a072635275a154a1a471a3715371437132717031
private theorem box27686_31_gram2245_checked : box27686_31_gram2245.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2244_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2245_run (by decide +kernel)

private def box27686_31_gram2246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2244_right.bind (run row27686Orientation.signs 32 0x862186b996b89675867561758193978386738573827398439541762184a082a032a021a0327061a5a67587a3a073a6539143a072635275a15471a3716371537143717031))).map Grid.toRows)
private def box27686_31_gram2246_run0 : Option (Grid 12) := box27686_31_gram2246_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2246_run0_eq : (box27686_31_gram2244_right.bind (run row27686Orientation.signs 32 0x862186b996b89675867561758193978386738573827398439541762184a082a032a021a0327061a5a67587a3a073a6539143a072635275a15471a3716371537143717031)) = box27686_31_gram2246_run0 := by decide +kernel

private def box27686_31_gram2246_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2246_run0.bind (run row27686Orientation.signs 2 0x862186b9))).map Grid.toRows)
private def box27686_31_gram2246_run32 : Option (Grid 12) := box27686_31_gram2246_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2246_run32_eq : (box27686_31_gram2246_run0.bind (run row27686Orientation.signs 2 0x862186b9)) = box27686_31_gram2246_run32 := by decide +kernel

private theorem box27686_31_gram2246_run : box27686_31_gram2244_right.bind (run row27686Orientation.signs 34 0x862186b996b89675867561758193978386738573827398439541762184a082a032a021a0327061a5a67587a3a073a6539143a072635275a15471a3716371537143717031) = box27686_31_gram2246_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x862186b996b89675867561758193978386738573827398439541762184a082a032a021a0327061a5a67587a3a073a6539143a072635275a15471a3716371537143717031 box27686_31_gram2246_run0_eq (box27686_31_gram2246_run32_eq)

def box27686_31_gram2246 : Tree 12 := .close 34 0x862186b996b89675867561758193978386738573827398439541762184a082a032a021a0327061a5a67587a3a073a6539143a072635275a15471a3716371537143717031
private theorem box27686_31_gram2246_checked : box27686_31_gram2246.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2244_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2246_run (by decide +kernel)

def box27686_31_gram2244 : Tree 12 := .split 22 0x63727653637298407653637284a08493a27352738073765363725371403132a043a787a3a07375a1a471a371 1 7 (-46737551794285) box27686_31_gram2245 box27686_31_gram2246
private theorem box27686_31_gram2244_checked : box27686_31_gram2244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2240_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2244_run box27686_31_gram2244_left_eq box27686_31_gram2244_right_eq box27686_31_gram2245_checked box27686_31_gram2246_checked

def box27686_31_gram2240 : Tree 12 := .split 3 0x327021737031 1 10 (103255660246078) box27686_31_gram2241 box27686_31_gram2244
private theorem box27686_31_gram2240_checked : box27686_31_gram2240.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2239_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2240_run box27686_31_gram2240_left_eq box27686_31_gram2240_right_eq box27686_31_gram2241_checked box27686_31_gram2244_checked

private def box27686_31_gram2247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2239_right.bind (run row27686Orientation.signs 8 0x21733270a2735073a072a37132717031))).map Grid.toRows)
private def box27686_31_gram2247_run0 : Option (Grid 12) := box27686_31_gram2247_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2247_run0_eq : (box27686_31_gram2239_right.bind (run row27686Orientation.signs 8 0x21733270a2735073a072a37132717031)) = box27686_31_gram2247_run0 := by decide +kernel

private theorem box27686_31_gram2247_run : box27686_31_gram2239_right.bind (run row27686Orientation.signs 8 0x21733270a2735073a072a37132717031) = box27686_31_gram2247_run0 :=
  box27686_31_gram2247_run0_eq

private def box27686_31_gram2247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2247_run0 0 0 1 10 (103255660246078) false).map Grid.toRows)
private def box27686_31_gram2247_left : Option (Grid 12) := box27686_31_gram2247_leftRows.map Grid.ofRows
private theorem box27686_31_gram2247_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2247_run0 0 0 1 10 (103255660246078) false = box27686_31_gram2247_left := by decide +kernel

private def box27686_31_gram2247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2247_run0 0 0 1 10 (103255660246078) true).map Grid.toRows)
private def box27686_31_gram2247_right : Option (Grid 12) := box27686_31_gram2247_rightRows.map Grid.ofRows
private theorem box27686_31_gram2247_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2247_run0 0 0 1 10 (103255660246078) true = box27686_31_gram2247_right := by decide +kernel

private def box27686_31_gram2248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2247_left.bind (run row27686Orientation.signs 25 0x7653637252a121a0984076536372a271503184a021a084935341403143a7a07380737653637287a175a154a1a471a371a271))).map Grid.toRows)
private def box27686_31_gram2248_run0 : Option (Grid 12) := box27686_31_gram2248_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2248_run0_eq : (box27686_31_gram2247_left.bind (run row27686Orientation.signs 25 0x7653637252a121a0984076536372a271503184a021a084935341403143a7a07380737653637287a175a154a1a471a371a271)) = box27686_31_gram2248_run0 := by decide +kernel

private theorem box27686_31_gram2248_run : box27686_31_gram2247_left.bind (run row27686Orientation.signs 25 0x7653637252a121a0984076536372a271503184a021a084935341403143a7a07380737653637287a175a154a1a471a371a271) = box27686_31_gram2248_run0 :=
  box27686_31_gram2248_run0_eq

private def box27686_31_gram2248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2248_run0 0 0 1 7 (-46737551794285) false).map Grid.toRows)
private def box27686_31_gram2248_left : Option (Grid 12) := box27686_31_gram2248_leftRows.map Grid.ofRows
private theorem box27686_31_gram2248_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2248_run0 0 0 1 7 (-46737551794285) false = box27686_31_gram2248_left := by decide +kernel

private def box27686_31_gram2248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2248_run0 0 0 1 7 (-46737551794285) true).map Grid.toRows)
private def box27686_31_gram2248_right : Option (Grid 12) := box27686_31_gram2248_rightRows.map Grid.ofRows
private theorem box27686_31_gram2248_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2248_run0 0 0 1 7 (-46737551794285) true = box27686_31_gram2248_right := by decide +kernel

private def box27686_31_gram2249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2248_left.bind (run row27686Orientation.signs 32 0x409898b696758675849397838573807397539843904387a185a1857153719541762184a021a061758193a073807391436152763287a175a1a4715471a37163714371a271527132717031))).map Grid.toRows)
private def box27686_31_gram2249_run0 : Option (Grid 12) := box27686_31_gram2249_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2249_run0_eq : (box27686_31_gram2248_left.bind (run row27686Orientation.signs 32 0x409898b696758675849397838573807397539843904387a185a1857153719541762184a021a061758193a073807391436152763287a175a1a4715471a37163714371a271527132717031)) = box27686_31_gram2249_run0 := by decide +kernel

private def box27686_31_gram2249_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2249_run0.bind (run row27686Orientation.signs 5 0x409898b6967586758493))).map Grid.toRows)
private def box27686_31_gram2249_run32 : Option (Grid 12) := box27686_31_gram2249_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2249_run32_eq : (box27686_31_gram2249_run0.bind (run row27686Orientation.signs 5 0x409898b6967586758493)) = box27686_31_gram2249_run32 := by decide +kernel

private theorem box27686_31_gram2249_run : box27686_31_gram2248_left.bind (run row27686Orientation.signs 37 0x409898b696758675849397838573807397539843904387a185a1857153719541762184a021a061758193a073807391436152763287a175a1a4715471a37163714371a271527132717031) = box27686_31_gram2249_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x409898b696758675849397838573807397539843904387a185a1857153719541762184a021a061758193a073807391436152763287a175a1a4715471a37163714371a271527132717031 box27686_31_gram2249_run0_eq (box27686_31_gram2249_run32_eq)

def box27686_31_gram2249 : Tree 12 := .close 37 0x409898b696758675849397838573807397539843904387a185a1857153719541762184a021a061758193a073807391436152763287a175a1a4715471a37163714371a271527132717031
private theorem box27686_31_gram2249_checked : box27686_31_gram2249.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2248_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2249_run (by decide +kernel)

private def box27686_31_gram2250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2248_right.bind (run row27686Orientation.signs 32 0x80626081826121a086b996b8967561758193978386738273817380739753984391436352763252a163715371a271954184a032a021a06370327043a761a5a675607587a35273a0738073765391436372a072607275a154a1a4715471a37153714371a2717031))).map Grid.toRows)
private def box27686_31_gram2250_run0 : Option (Grid 12) := box27686_31_gram2250_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2250_run0_eq : (box27686_31_gram2248_right.bind (run row27686Orientation.signs 32 0x80626081826121a086b996b8967561758193978386738273817380739753984391436352763252a163715371a271954184a032a021a06370327043a761a5a675607587a35273a0738073765391436372a072607275a154a1a4715471a37153714371a2717031)) = box27686_31_gram2250_run0 := by decide +kernel

private def box27686_31_gram2250_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2250_run0.bind (run row27686Orientation.signs 19 0x80626081826121a086b996b89675617581939783867382738173807397539843914363527632))).map Grid.toRows)
private def box27686_31_gram2250_run32 : Option (Grid 12) := box27686_31_gram2250_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2250_run32_eq : (box27686_31_gram2250_run0.bind (run row27686Orientation.signs 19 0x80626081826121a086b996b89675617581939783867382738173807397539843914363527632)) = box27686_31_gram2250_run32 := by decide +kernel

private theorem box27686_31_gram2250_run : box27686_31_gram2248_right.bind (run row27686Orientation.signs 51 0x80626081826121a086b996b8967561758193978386738273817380739753984391436352763252a163715371a271954184a032a021a06370327043a761a5a675607587a35273a0738073765391436372a072607275a154a1a4715471a37153714371a2717031) = box27686_31_gram2250_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x80626081826121a086b996b8967561758193978386738273817380739753984391436352763252a163715371a271954184a032a021a06370327043a761a5a675607587a35273a0738073765391436372a072607275a154a1a4715471a37153714371a2717031 box27686_31_gram2250_run0_eq (box27686_31_gram2250_run32_eq)

def box27686_31_gram2250 : Tree 12 := .close 51 0x80626081826121a086b996b8967561758193978386738273817380739753984391436352763252a163715371a271954184a032a021a06370327043a761a5a675607587a35273a0738073765391436372a072607275a154a1a4715471a37153714371a2717031
private theorem box27686_31_gram2250_checked : box27686_31_gram2250.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2248_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2250_run (by decide +kernel)

def box27686_31_gram2248 : Tree 12 := .split 25 0x7653637252a121a0984076536372a271503184a021a084935341403143a7a07380737653637287a175a154a1a471a371a271 1 7 (-46737551794285) box27686_31_gram2249 box27686_31_gram2250
private theorem box27686_31_gram2248_checked : box27686_31_gram2248.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2247_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2248_run box27686_31_gram2248_left_eq box27686_31_gram2248_right_eq box27686_31_gram2249_checked box27686_31_gram2250_checked

private def box27686_31_gram2251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2247_right.bind (run row27686Orientation.signs 25 0x637252a121a0984076536372a27184a021a084938073765363725341403143a787a3a0737653637275a154a1a471a371a271))).map Grid.toRows)
private def box27686_31_gram2251_run0 : Option (Grid 12) := box27686_31_gram2251_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2251_run0_eq : (box27686_31_gram2247_right.bind (run row27686Orientation.signs 25 0x637252a121a0984076536372a27184a021a084938073765363725341403143a787a3a0737653637275a154a1a471a371a271)) = box27686_31_gram2251_run0 := by decide +kernel

private theorem box27686_31_gram2251_run : box27686_31_gram2247_right.bind (run row27686Orientation.signs 25 0x637252a121a0984076536372a27184a021a084938073765363725341403143a787a3a0737653637275a154a1a471a371a271) = box27686_31_gram2251_run0 :=
  box27686_31_gram2251_run0_eq

private def box27686_31_gram2251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2251_run0 0 0 1 7 (-46737551794285) false).map Grid.toRows)
private def box27686_31_gram2251_left : Option (Grid 12) := box27686_31_gram2251_leftRows.map Grid.ofRows
private theorem box27686_31_gram2251_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2251_run0 0 0 1 7 (-46737551794285) false = box27686_31_gram2251_left := by decide +kernel

private def box27686_31_gram2251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2251_run0 0 0 1 7 (-46737551794285) true).map Grid.toRows)
private def box27686_31_gram2251_right : Option (Grid 12) := box27686_31_gram2251_rightRows.map Grid.ofRows
private theorem box27686_31_gram2251_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2251_run0 0 0 1 7 (-46737551794285) true = box27686_31_gram2251_right := by decide +kernel

private def box27686_31_gram2252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2251_left.bind (run row27686Orientation.signs 32 0x862186b996b89675867561758193978385738273984395418621762184a082a021a061a587a3a073a6539143a072635275a1a4715471a37153714371a271527132717031))).map Grid.toRows)
private def box27686_31_gram2252_run0 : Option (Grid 12) := box27686_31_gram2252_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2252_run0_eq : (box27686_31_gram2251_left.bind (run row27686Orientation.signs 32 0x862186b996b89675867561758193978385738273984395418621762184a082a021a061a587a3a073a6539143a072635275a1a4715471a37153714371a271527132717031)) = box27686_31_gram2252_run0 := by decide +kernel

private def box27686_31_gram2252_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2252_run0.bind (run row27686Orientation.signs 2 0x862186b9))).map Grid.toRows)
private def box27686_31_gram2252_run32 : Option (Grid 12) := box27686_31_gram2252_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2252_run32_eq : (box27686_31_gram2252_run0.bind (run row27686Orientation.signs 2 0x862186b9)) = box27686_31_gram2252_run32 := by decide +kernel

private theorem box27686_31_gram2252_run : box27686_31_gram2251_left.bind (run row27686Orientation.signs 34 0x862186b996b89675867561758193978385738273984395418621762184a082a021a061a587a3a073a6539143a072635275a1a4715471a37153714371a271527132717031) = box27686_31_gram2252_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x862186b996b89675867561758193978385738273984395418621762184a082a021a061a587a3a073a6539143a072635275a1a4715471a37153714371a271527132717031 box27686_31_gram2252_run0_eq (box27686_31_gram2252_run32_eq)

def box27686_31_gram2252 : Tree 12 := .close 34 0x862186b996b89675867561758193978385738273984395418621762184a082a021a061a587a3a073a6539143a072635275a1a4715471a37153714371a271527132717031
private theorem box27686_31_gram2252_checked : box27686_31_gram2252.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2251_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2252_run (by decide +kernel)

private def box27686_31_gram2253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2251_right.bind (run row27686Orientation.signs 32 0x856286718261762186b996b896756175819397838673857382735273984391436352763252a163715371954184a021a06370327043a732a761a5a67587a35273a07376539143a072607275a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_31_gram2253_run0 : Option (Grid 12) := box27686_31_gram2253_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2253_run0_eq : (box27686_31_gram2251_right.bind (run row27686Orientation.signs 32 0x856286718261762186b996b896756175819397838673857382735273984391436352763252a163715371954184a021a06370327043a732a761a5a67587a35273a07376539143a072607275a1a4715471a371537143717031)) = box27686_31_gram2253_run0 := by decide +kernel

private def box27686_31_gram2253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2253_run0.bind (run row27686Orientation.signs 12 0x856286718261762186b996b8967561758193978386738573))).map Grid.toRows)
private def box27686_31_gram2253_run32 : Option (Grid 12) := box27686_31_gram2253_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2253_run32_eq : (box27686_31_gram2253_run0.bind (run row27686Orientation.signs 12 0x856286718261762186b996b8967561758193978386738573)) = box27686_31_gram2253_run32 := by decide +kernel

private theorem box27686_31_gram2253_run : box27686_31_gram2251_right.bind (run row27686Orientation.signs 44 0x856286718261762186b996b896756175819397838673857382735273984391436352763252a163715371954184a021a06370327043a732a761a5a67587a35273a07376539143a072607275a1a4715471a371537143717031) = box27686_31_gram2253_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x856286718261762186b996b896756175819397838673857382735273984391436352763252a163715371954184a021a06370327043a732a761a5a67587a35273a07376539143a072607275a1a4715471a371537143717031 box27686_31_gram2253_run0_eq (box27686_31_gram2253_run32_eq)

def box27686_31_gram2253 : Tree 12 := .close 44 0x856286718261762186b996b896756175819397838673857382735273984391436352763252a163715371954184a021a06370327043a732a761a5a67587a35273a07376539143a072607275a1a4715471a371537143717031
private theorem box27686_31_gram2253_checked : box27686_31_gram2253.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2251_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2253_run (by decide +kernel)

def box27686_31_gram2251 : Tree 12 := .split 25 0x637252a121a0984076536372a27184a021a084938073765363725341403143a787a3a0737653637275a154a1a471a371a271 1 7 (-46737551794285) box27686_31_gram2252 box27686_31_gram2253
private theorem box27686_31_gram2251_checked : box27686_31_gram2251.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2247_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2251_run box27686_31_gram2251_left_eq box27686_31_gram2251_right_eq box27686_31_gram2252_checked box27686_31_gram2253_checked

def box27686_31_gram2247 : Tree 12 := .split 8 0x21733270a2735073a072a37132717031 1 10 (103255660246078) box27686_31_gram2248 box27686_31_gram2251
private theorem box27686_31_gram2247_checked : box27686_31_gram2247.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2239_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2247_run box27686_31_gram2247_left_eq box27686_31_gram2247_right_eq box27686_31_gram2248_checked box27686_31_gram2251_checked

def box27686_31_gram2239 : Tree 12 := .split 1 0x75a1 3 7 (98393156724221) box27686_31_gram2240 box27686_31_gram2247
private theorem box27686_31_gram2239_checked : box27686_31_gram2239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2238_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2239_run box27686_31_gram2239_left_eq box27686_31_gram2239_right_eq box27686_31_gram2240_checked box27686_31_gram2247_checked

private def box27686_31_gram2254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2238_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_31_gram2254_run0 : Option (Grid 12) := box27686_31_gram2254_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2254_run0_eq : (box27686_31_gram2238_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_31_gram2254_run0 := by decide +kernel

private theorem box27686_31_gram2254_run : box27686_31_gram2238_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_31_gram2254_run0 :=
  box27686_31_gram2254_run0_eq

private def box27686_31_gram2254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2254_run0 0 0 3 7 (98393156724221) false).map Grid.toRows)
private def box27686_31_gram2254_left : Option (Grid 12) := box27686_31_gram2254_leftRows.map Grid.ofRows
private theorem box27686_31_gram2254_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2254_run0 0 0 3 7 (98393156724221) false = box27686_31_gram2254_left := by decide +kernel

private def box27686_31_gram2254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2254_run0 0 0 3 7 (98393156724221) true).map Grid.toRows)
private def box27686_31_gram2254_right : Option (Grid 12) := box27686_31_gram2254_rightRows.map Grid.ofRows
private theorem box27686_31_gram2254_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2254_run0 0 0 3 7 (98393156724221) true = box27686_31_gram2254_right := by decide +kernel

private def box27686_31_gram2255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2254_left.bind (run row27686Orientation.signs 11 0x63727653637276536372765363722173327053717031))).map Grid.toRows)
private def box27686_31_gram2255_run0 : Option (Grid 12) := box27686_31_gram2255_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2255_run0_eq : (box27686_31_gram2254_left.bind (run row27686Orientation.signs 11 0x63727653637276536372765363722173327053717031)) = box27686_31_gram2255_run0 := by decide +kernel

private theorem box27686_31_gram2255_run : box27686_31_gram2254_left.bind (run row27686Orientation.signs 11 0x63727653637276536372765363722173327053717031) = box27686_31_gram2255_run0 :=
  box27686_31_gram2255_run0_eq

private def box27686_31_gram2255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2255_run0 0 0 1 10 (103255660246078) false).map Grid.toRows)
private def box27686_31_gram2255_left : Option (Grid 12) := box27686_31_gram2255_leftRows.map Grid.ofRows
private theorem box27686_31_gram2255_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2255_run0 0 0 1 10 (103255660246078) false = box27686_31_gram2255_left := by decide +kernel

private def box27686_31_gram2255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2255_run0 0 0 1 10 (103255660246078) true).map Grid.toRows)
private def box27686_31_gram2255_right : Option (Grid 12) := box27686_31_gram2255_rightRows.map Grid.ofRows
private theorem box27686_31_gram2255_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2255_run0 0 0 1 10 (103255660246078) true = box27686_31_gram2255_right := by decide +kernel

private def box27686_31_gram2256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2255_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b6819396718671762186b996b898b6617596718671762196b861758671762161758173762161759783975387a195417621983061a58073a653765391436352537143a787a3527375a154a1a471a371))).map Grid.toRows)
private def box27686_31_gram2256_run0 : Option (Grid 12) := box27686_31_gram2256_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2256_run0_eq : (box27686_31_gram2255_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b6819396718671762186b996b898b6617596718671762196b861758671762161758173762161759783975387a195417621983061a58073a653765391436352537143a787a3527375a154a1a471a371)) = box27686_31_gram2256_run0 := by decide +kernel

private def box27686_31_gram2256_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2256_run0.bind (run row27686Orientation.signs 13 0x70627681608186b996b898b6819396718671762186b996b898b6))).map Grid.toRows)
private def box27686_31_gram2256_run32 : Option (Grid 12) := box27686_31_gram2256_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2256_run32_eq : (box27686_31_gram2256_run0.bind (run row27686Orientation.signs 13 0x70627681608186b996b898b6819396718671762186b996b898b6)) = box27686_31_gram2256_run32 := by decide +kernel

private theorem box27686_31_gram2256_run : box27686_31_gram2255_left.bind (run row27686Orientation.signs 45 0x70627681608186b996b898b6819396718671762186b996b898b6617596718671762196b861758671762161758173762161759783975387a195417621983061a58073a653765391436352537143a787a3527375a154a1a471a371) = box27686_31_gram2256_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x70627681608186b996b898b6819396718671762186b996b898b6617596718671762196b861758671762161758173762161759783975387a195417621983061a58073a653765391436352537143a787a3527375a154a1a471a371 box27686_31_gram2256_run0_eq (box27686_31_gram2256_run32_eq)

def box27686_31_gram2256 : Tree 12 := .close 45 0x70627681608186b996b898b6819396718671762186b996b898b6617596718671762196b861758671762161758173762161759783975387a195417621983061a58073a653765391436352537143a787a3527375a154a1a471a371
private theorem box27686_31_gram2256_checked : box27686_31_gram2256.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2255_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2256_run (by decide +kernel)

private def box27686_31_gram2257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2255_right.bind (run row27686Orientation.signs 32 0x826186b996b898b66175819396718671762186b996b898b69671867196b861758671762198306175817376216175807397539541762161a58273a653765391436352537143a787a3527375a154a1a471a371))).map Grid.toRows)
private def box27686_31_gram2257_run0 : Option (Grid 12) := box27686_31_gram2257_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2257_run0_eq : (box27686_31_gram2255_right.bind (run row27686Orientation.signs 32 0x826186b996b898b66175819396718671762186b996b898b69671867196b861758671762198306175817376216175807397539541762161a58273a653765391436352537143a787a3527375a154a1a471a371)) = box27686_31_gram2257_run0 := by decide +kernel

private def box27686_31_gram2257_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2257_run0.bind (run row27686Orientation.signs 9 0x826186b996b898b661758193967186717621))).map Grid.toRows)
private def box27686_31_gram2257_run32 : Option (Grid 12) := box27686_31_gram2257_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2257_run32_eq : (box27686_31_gram2257_run0.bind (run row27686Orientation.signs 9 0x826186b996b898b661758193967186717621)) = box27686_31_gram2257_run32 := by decide +kernel

private theorem box27686_31_gram2257_run : box27686_31_gram2255_right.bind (run row27686Orientation.signs 41 0x826186b996b898b66175819396718671762186b996b898b69671867196b861758671762198306175817376216175807397539541762161a58273a653765391436352537143a787a3527375a154a1a471a371) = box27686_31_gram2257_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x826186b996b898b66175819396718671762186b996b898b69671867196b861758671762198306175817376216175807397539541762161a58273a653765391436352537143a787a3527375a154a1a471a371 box27686_31_gram2257_run0_eq (box27686_31_gram2257_run32_eq)

def box27686_31_gram2257 : Tree 12 := .close 41 0x826186b996b898b66175819396718671762186b996b898b69671867196b861758671762198306175817376216175807397539541762161a58273a653765391436352537143a787a3527375a154a1a471a371
private theorem box27686_31_gram2257_checked : box27686_31_gram2257.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2255_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2257_run (by decide +kernel)

def box27686_31_gram2255 : Tree 12 := .split 11 0x63727653637276536372765363722173327053717031 1 10 (103255660246078) box27686_31_gram2256 box27686_31_gram2257
private theorem box27686_31_gram2255_checked : box27686_31_gram2255.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2254_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2255_run box27686_31_gram2255_left_eq box27686_31_gram2255_right_eq box27686_31_gram2256_checked box27686_31_gram2257_checked

private def box27686_31_gram2258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2254_right.bind (run row27686Orientation.signs 10 0x2173765363723270a2735073a072a37153717031))).map Grid.toRows)
private def box27686_31_gram2258_run0 : Option (Grid 12) := box27686_31_gram2258_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2258_run0_eq : (box27686_31_gram2254_right.bind (run row27686Orientation.signs 10 0x2173765363723270a2735073a072a37153717031)) = box27686_31_gram2258_run0 := by decide +kernel

private theorem box27686_31_gram2258_run : box27686_31_gram2254_right.bind (run row27686Orientation.signs 10 0x2173765363723270a2735073a072a37153717031) = box27686_31_gram2258_run0 :=
  box27686_31_gram2258_run0_eq

private def box27686_31_gram2258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2258_run0 0 0 1 10 (103255660246078) false).map Grid.toRows)
private def box27686_31_gram2258_left : Option (Grid 12) := box27686_31_gram2258_leftRows.map Grid.ofRows
private theorem box27686_31_gram2258_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2258_run0 0 0 1 10 (103255660246078) false = box27686_31_gram2258_left := by decide +kernel

private def box27686_31_gram2258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2258_run0 0 0 1 10 (103255660246078) true).map Grid.toRows)
private def box27686_31_gram2258_right : Option (Grid 12) := box27686_31_gram2258_rightRows.map Grid.ofRows
private theorem box27686_31_gram2258_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2258_run0 0 0 1 10 (103255660246078) true = box27686_31_gram2258_right := by decide +kernel

private def box27686_31_gram2259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2258_left.bind (run row27686Orientation.signs 24 0x6372765363727653637240519541527376539143637250a15371983043a787a380737653637287a175a154a1a471a371))).map Grid.toRows)
private def box27686_31_gram2259_run0 : Option (Grid 12) := box27686_31_gram2259_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2259_run0_eq : (box27686_31_gram2258_left.bind (run row27686Orientation.signs 24 0x6372765363727653637240519541527376539143637250a15371983043a787a380737653637287a175a154a1a471a371)) = box27686_31_gram2259_run0 := by decide +kernel

private theorem box27686_31_gram2259_run : box27686_31_gram2258_left.bind (run row27686Orientation.signs 24 0x6372765363727653637240519541527376539143637250a15371983043a787a380737653637287a175a154a1a471a371) = box27686_31_gram2259_run0 :=
  box27686_31_gram2259_run0_eq

private def box27686_31_gram2259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2259_run0 0 0 1 7 (-35863253350089) false).map Grid.toRows)
private def box27686_31_gram2259_left : Option (Grid 12) := box27686_31_gram2259_leftRows.map Grid.ofRows
private theorem box27686_31_gram2259_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2259_run0 0 0 1 7 (-35863253350089) false = box27686_31_gram2259_left := by decide +kernel

private def box27686_31_gram2259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2259_run0 0 0 1 7 (-35863253350089) true).map Grid.toRows)
private def box27686_31_gram2259_right : Option (Grid 12) := box27686_31_gram2259_rightRows.map Grid.ofRows
private theorem box27686_31_gram2259_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2259_run0 0 0 1 7 (-35863253350089) true = box27686_31_gram2259_right := by decide +kernel

private def box27686_31_gram2260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2259_left.bind (run row27686Orientation.signs 32 0x826121a086b996b89675867561759783867385738273817398434371a2719541762184a032a021a0327043a761a5a67587a3a0738073a653a072635275a154a1a4715471a37163715371a2717031))).map Grid.toRows)
private def box27686_31_gram2260_run0 : Option (Grid 12) := box27686_31_gram2260_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2260_run0_eq : (box27686_31_gram2259_left.bind (run row27686Orientation.signs 32 0x826121a086b996b89675867561759783867385738273817398434371a2719541762184a032a021a0327043a761a5a67587a3a0738073a653a072635275a154a1a4715471a37163715371a2717031)) = box27686_31_gram2260_run0 := by decide +kernel

private def box27686_31_gram2260_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2260_run0.bind (run row27686Orientation.signs 7 0x826121a086b996b8967586756175))).map Grid.toRows)
private def box27686_31_gram2260_run32 : Option (Grid 12) := box27686_31_gram2260_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2260_run32_eq : (box27686_31_gram2260_run0.bind (run row27686Orientation.signs 7 0x826121a086b996b8967586756175)) = box27686_31_gram2260_run32 := by decide +kernel

private theorem box27686_31_gram2260_run : box27686_31_gram2259_left.bind (run row27686Orientation.signs 39 0x826121a086b996b89675867561759783867385738273817398434371a2719541762184a032a021a0327043a761a5a67587a3a0738073a653a072635275a154a1a4715471a37163715371a2717031) = box27686_31_gram2260_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x826121a086b996b89675867561759783867385738273817398434371a2719541762184a032a021a0327043a761a5a67587a3a0738073a653a072635275a154a1a4715471a37163715371a2717031 box27686_31_gram2260_run0_eq (box27686_31_gram2260_run32_eq)

def box27686_31_gram2260 : Tree 12 := .close 39 0x826121a086b996b89675867561759783867385738273817398434371a2719541762184a032a021a0327043a761a5a67587a3a0738073a653a072635275a154a1a4715471a37163715371a2717031
private theorem box27686_31_gram2260_checked : box27686_31_gram2260.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2259_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2260_run (by decide +kernel)

private def box27686_31_gram2261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2259_right.bind (run row27686Orientation.signs 32 0x96b898b696759753867197419541762121a0983096b821a78675617598a38573817380739043a971867154715371a271762121a0a94043a761a56175a97487a3a0739753a6539143a072635275a1a37153714371a2717031))).map Grid.toRows)
private def box27686_31_gram2261_run0 : Option (Grid 12) := box27686_31_gram2261_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2261_run0_eq : (box27686_31_gram2259_right.bind (run row27686Orientation.signs 32 0x96b898b696759753867197419541762121a0983096b821a78675617598a38573817380739043a971867154715371a271762121a0a94043a761a56175a97487a3a0739753a6539143a072635275a1a37153714371a2717031)) = box27686_31_gram2261_run0 := by decide +kernel

private def box27686_31_gram2261_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2261_run0.bind (run row27686Orientation.signs 12 0x96b898b696759753867197419541762121a0983096b821a7))).map Grid.toRows)
private def box27686_31_gram2261_run32 : Option (Grid 12) := box27686_31_gram2261_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2261_run32_eq : (box27686_31_gram2261_run0.bind (run row27686Orientation.signs 12 0x96b898b696759753867197419541762121a0983096b821a7)) = box27686_31_gram2261_run32 := by decide +kernel

private theorem box27686_31_gram2261_run : box27686_31_gram2259_right.bind (run row27686Orientation.signs 44 0x96b898b696759753867197419541762121a0983096b821a78675617598a38573817380739043a971867154715371a271762121a0a94043a761a56175a97487a3a0739753a6539143a072635275a1a37153714371a2717031) = box27686_31_gram2261_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x96b898b696759753867197419541762121a0983096b821a78675617598a38573817380739043a971867154715371a271762121a0a94043a761a56175a97487a3a0739753a6539143a072635275a1a37153714371a2717031 box27686_31_gram2261_run0_eq (box27686_31_gram2261_run32_eq)

def box27686_31_gram2261 : Tree 12 := .close 44 0x96b898b696759753867197419541762121a0983096b821a78675617598a38573817380739043a971867154715371a271762121a0a94043a761a56175a97487a3a0739753a6539143a072635275a1a37153714371a2717031
private theorem box27686_31_gram2261_checked : box27686_31_gram2261.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2259_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2261_run (by decide +kernel)

def box27686_31_gram2259 : Tree 12 := .split 24 0x6372765363727653637240519541527376539143637250a15371983043a787a380737653637287a175a154a1a471a371 1 7 (-35863253350089) box27686_31_gram2260 box27686_31_gram2261
private theorem box27686_31_gram2259_checked : box27686_31_gram2259.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2258_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2259_run box27686_31_gram2259_left_eq box27686_31_gram2259_right_eq box27686_31_gram2260_checked box27686_31_gram2261_checked

private def box27686_31_gram2262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2258_right.bind (run row27686Orientation.signs 32 0x6082607276816081826186b996b898b6617596718671762196b86175867176216175762161a59753a65376536352954121a097409830a273827352738073914363725371405143a732a787a3a0737653637275a154a1a471a371))).map Grid.toRows)
private def box27686_31_gram2262_run0 : Option (Grid 12) := box27686_31_gram2262_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2262_run0_eq : (box27686_31_gram2258_right.bind (run row27686Orientation.signs 32 0x6082607276816081826186b996b898b6617596718671762196b86175867176216175762161a59753a65376536352954121a097409830a273827352738073914363725371405143a732a787a3a0737653637275a154a1a471a371)) = box27686_31_gram2262_run0 := by decide +kernel

private def box27686_31_gram2262_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2262_run0.bind (run row27686Orientation.signs 13 0x6082607276816081826186b996b898b6617596718671762196b8))).map Grid.toRows)
private def box27686_31_gram2262_run32 : Option (Grid 12) := box27686_31_gram2262_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2262_run32_eq : (box27686_31_gram2262_run0.bind (run row27686Orientation.signs 13 0x6082607276816081826186b996b898b6617596718671762196b8)) = box27686_31_gram2262_run32 := by decide +kernel

private theorem box27686_31_gram2262_run : box27686_31_gram2258_right.bind (run row27686Orientation.signs 45 0x6082607276816081826186b996b898b6617596718671762196b86175867176216175762161a59753a65376536352954121a097409830a273827352738073914363725371405143a732a787a3a0737653637275a154a1a471a371) = box27686_31_gram2262_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x6082607276816081826186b996b898b6617596718671762196b86175867176216175762161a59753a65376536352954121a097409830a273827352738073914363725371405143a732a787a3a0737653637275a154a1a471a371 box27686_31_gram2262_run0_eq (box27686_31_gram2262_run32_eq)

def box27686_31_gram2262 : Tree 12 := .close 45 0x6082607276816081826186b996b898b6617596718671762196b86175867176216175762161a59753a65376536352954121a097409830a273827352738073914363725371405143a732a787a3a0737653637275a154a1a471a371
private theorem box27686_31_gram2262_checked : box27686_31_gram2262.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2258_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2262_run (by decide +kernel)

def box27686_31_gram2258 : Tree 12 := .split 10 0x2173765363723270a2735073a072a37153717031 1 10 (103255660246078) box27686_31_gram2259 box27686_31_gram2262
private theorem box27686_31_gram2258_checked : box27686_31_gram2258.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2254_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2258_run box27686_31_gram2258_left_eq box27686_31_gram2258_right_eq box27686_31_gram2259_checked box27686_31_gram2262_checked

def box27686_31_gram2254 : Tree 12 := .split 1 0x75a1 3 7 (98393156724221) box27686_31_gram2255 box27686_31_gram2258
private theorem box27686_31_gram2254_checked : box27686_31_gram2254.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2238_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2254_run box27686_31_gram2254_left_eq box27686_31_gram2254_right_eq box27686_31_gram2255_checked box27686_31_gram2258_checked

def box27686_31_gram2238 : Tree 12 := .split 0 0x0 1 7 (-41300402572187) box27686_31_gram2239 box27686_31_gram2254
theorem box27686_31_gram2238_checked : box27686_31_gram2238.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2237_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2238_run box27686_31_gram2238_left_eq box27686_31_gram2238_right_eq box27686_31_gram2239_checked box27686_31_gram2254_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
