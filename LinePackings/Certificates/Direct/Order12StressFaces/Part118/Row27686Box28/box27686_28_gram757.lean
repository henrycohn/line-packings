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
private def box27686_28_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram756_left.bind (run row27686Orientation.signs 5 0xa031327075a3a3717031))).map Grid.toRows)
private def box27686_28_gram757_run0 : Option (Grid 12) := box27686_28_gram757_run0Rows.map Grid.ofRows
private theorem box27686_28_gram757_run0_eq : (box27686_28_gram756_left.bind (run row27686Orientation.signs 5 0xa031327075a3a3717031)) = box27686_28_gram757_run0 := by decide +kernel

private theorem box27686_28_gram757_run : box27686_28_gram756_left.bind (run row27686Orientation.signs 5 0xa031327075a3a3717031) = box27686_28_gram757_run0 :=
  box27686_28_gram757_run0_eq

private def box27686_28_gram757_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram757_run0 0 0 1 7 (-85142843986939) false).map Grid.toRows)
private def box27686_28_gram757_left : Option (Grid 12) := box27686_28_gram757_leftRows.map Grid.ofRows
private theorem box27686_28_gram757_left_eq : splitChild? row27686Orientation.signs box27686_28_gram757_run0 0 0 1 7 (-85142843986939) false = box27686_28_gram757_left := by decide +kernel

private def box27686_28_gram757_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram757_run0 0 0 1 7 (-85142843986939) true).map Grid.toRows)
private def box27686_28_gram757_right : Option (Grid 12) := box27686_28_gram757_rightRows.map Grid.ofRows
private theorem box27686_28_gram757_right_eq : splitChild? row27686Orientation.signs box27686_28_gram757_run0 0 0 1 7 (-85142843986939) true = box27686_28_gram757_right := by decide +kernel

private def box27686_28_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram757_left.bind (run row27686Orientation.signs 27 0x5273a940984063206052a47184719731a03150314031327087a380a384935273a173a07398539543914375a15471a371537143717031))).map Grid.toRows)
private def box27686_28_gram758_run0 : Option (Grid 12) := box27686_28_gram758_run0Rows.map Grid.ofRows
private theorem box27686_28_gram758_run0_eq : (box27686_28_gram757_left.bind (run row27686Orientation.signs 27 0x5273a940984063206052a47184719731a03150314031327087a380a384935273a173a07398539543914375a15471a371537143717031)) = box27686_28_gram758_run0 := by decide +kernel

private theorem box27686_28_gram758_run : box27686_28_gram757_left.bind (run row27686Orientation.signs 27 0x5273a940984063206052a47184719731a03150314031327087a380a384935273a173a07398539543914375a15471a371537143717031) = box27686_28_gram758_run0 :=
  box27686_28_gram758_run0_eq

private def box27686_28_gram758_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram758_run0 0 0 1 10 (150917896397426) false).map Grid.toRows)
private def box27686_28_gram758_left : Option (Grid 12) := box27686_28_gram758_leftRows.map Grid.ofRows
private theorem box27686_28_gram758_left_eq : splitChild? row27686Orientation.signs box27686_28_gram758_run0 0 0 1 10 (150917896397426) false = box27686_28_gram758_left := by decide +kernel

private def box27686_28_gram758_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram758_run0 0 0 1 10 (150917896397426) true).map Grid.toRows)
private def box27686_28_gram758_right : Option (Grid 12) := box27686_28_gram758_rightRows.map Grid.ofRows
private theorem box27686_28_gram758_right_eq : splitChild? row27686Orientation.signs box27686_28_gram758_run0 0 0 1 10 (150917896397426) true = box27686_28_gram758_right := by decide +kernel

private def box27686_28_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram758_left.bind (run row27686Orientation.signs 24 0x9610a6756052763261a55273a653635232a0a273527332a0a27332a0a94090a3a273a94090a387a175a154a1a471a031))).map Grid.toRows)
private def box27686_28_gram759_run0 : Option (Grid 12) := box27686_28_gram759_run0Rows.map Grid.ofRows
private theorem box27686_28_gram759_run0_eq : (box27686_28_gram758_left.bind (run row27686Orientation.signs 24 0x9610a6756052763261a55273a653635232a0a273527332a0a27332a0a94090a3a273a94090a387a175a154a1a471a031)) = box27686_28_gram759_run0 := by decide +kernel

private theorem box27686_28_gram759_run : box27686_28_gram758_left.bind (run row27686Orientation.signs 24 0x9610a6756052763261a55273a653635232a0a273527332a0a27332a0a94090a3a273a94090a387a175a154a1a471a031) = box27686_28_gram759_run0 :=
  box27686_28_gram759_run0_eq

private def box27686_28_gram759_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram759_run0 0 0 3 7 (-20210692644388) false).map Grid.toRows)
private def box27686_28_gram759_left : Option (Grid 12) := box27686_28_gram759_leftRows.map Grid.ofRows
private theorem box27686_28_gram759_left_eq : splitChild? row27686Orientation.signs box27686_28_gram759_run0 0 0 3 7 (-20210692644388) false = box27686_28_gram759_left := by decide +kernel

private def box27686_28_gram759_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram759_run0 0 0 3 7 (-20210692644388) true).map Grid.toRows)
private def box27686_28_gram759_right : Option (Grid 12) := box27686_28_gram759_rightRows.map Grid.ofRows
private theorem box27686_28_gram759_right_eq : splitChild? row27686Orientation.signs box27686_28_gram759_run0 0 0 3 7 (-20210692644388) true = box27686_28_gram759_right := by decide +kernel

private def box27686_28_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram759_left.bind (run row27686Orientation.signs 32 0x63a996b898b6a6759873967376926352763263719731862132a0a9409740914086b961a596a392a390a39873a2738273527381732173a6536352763287a163715371a031403132a0a9409740a67587a375a390a3a27352738173a07363527632a371537143717031))).map Grid.toRows)
private def box27686_28_gram760_run0 : Option (Grid 12) := box27686_28_gram760_run0Rows.map Grid.ofRows
private theorem box27686_28_gram760_run0_eq : (box27686_28_gram759_left.bind (run row27686Orientation.signs 32 0x63a996b898b6a6759873967376926352763263719731862132a0a9409740914086b961a596a392a390a39873a2738273527381732173a6536352763287a163715371a031403132a0a9409740a67587a375a390a3a27352738173a07363527632a371537143717031)) = box27686_28_gram760_run0 := by decide +kernel

private def box27686_28_gram760_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram760_run0.bind (run row27686Orientation.signs 20 0x63a996b898b6a6759873967376926352763263719731862132a0a9409740914086b961a596a392a3))).map Grid.toRows)
private def box27686_28_gram760_run32 : Option (Grid 12) := box27686_28_gram760_run32Rows.map Grid.ofRows
private theorem box27686_28_gram760_run32_eq : (box27686_28_gram760_run0.bind (run row27686Orientation.signs 20 0x63a996b898b6a6759873967376926352763263719731862132a0a9409740914086b961a596a392a3)) = box27686_28_gram760_run32 := by decide +kernel

private theorem box27686_28_gram760_run : box27686_28_gram759_left.bind (run row27686Orientation.signs 52 0x63a996b898b6a6759873967376926352763263719731862132a0a9409740914086b961a596a392a390a39873a2738273527381732173a6536352763287a163715371a031403132a0a9409740a67587a375a390a3a27352738173a07363527632a371537143717031) = box27686_28_gram760_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x63a996b898b6a6759873967376926352763263719731862132a0a9409740914086b961a596a392a390a39873a2738273527381732173a6536352763287a163715371a031403132a0a9409740a67587a375a390a3a27352738173a07363527632a371537143717031 box27686_28_gram760_run0_eq (box27686_28_gram760_run32_eq)

def box27686_28_gram760 : Tree 12 := .close 52 0x63a996b898b6a6759873967376926352763263719731862132a0a9409740914086b961a596a392a390a39873a2738273527381732173a6536352763287a163715371a031403132a0a9409740a67587a375a390a3a27352738173a07363527632a371537143717031
private theorem box27686_28_gram760_checked : box27686_28_gram760.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram759_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram760_run (by decide +kernel)

private def box27686_28_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram759_right.bind (run row27686Orientation.signs 32 0x92659574967352739753769295627632637192a096b896a392a3635276326371862132a086b961a5a67596a39873a2738273527381732173a6536352763287a132a0a940974087a3a27352738173a073a37163717031))).map Grid.toRows)
private def box27686_28_gram761_run0 : Option (Grid 12) := box27686_28_gram761_run0Rows.map Grid.ofRows
private theorem box27686_28_gram761_run0_eq : (box27686_28_gram759_right.bind (run row27686Orientation.signs 32 0x92659574967352739753769295627632637192a096b896a392a3635276326371862132a086b961a5a67596a39873a2738273527381732173a6536352763287a132a0a940974087a3a27352738173a073a37163717031)) = box27686_28_gram761_run0 := by decide +kernel

private def box27686_28_gram761_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram761_run0.bind (run row27686Orientation.signs 11 0x92659574967352739753769295627632637192a096b8))).map Grid.toRows)
private def box27686_28_gram761_run32 : Option (Grid 12) := box27686_28_gram761_run32Rows.map Grid.ofRows
private theorem box27686_28_gram761_run32_eq : (box27686_28_gram761_run0.bind (run row27686Orientation.signs 11 0x92659574967352739753769295627632637192a096b8)) = box27686_28_gram761_run32 := by decide +kernel

private theorem box27686_28_gram761_run : box27686_28_gram759_right.bind (run row27686Orientation.signs 43 0x92659574967352739753769295627632637192a096b896a392a3635276326371862132a086b961a5a67596a39873a2738273527381732173a6536352763287a132a0a940974087a3a27352738173a073a37163717031) = box27686_28_gram761_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x92659574967352739753769295627632637192a096b896a392a3635276326371862132a086b961a5a67596a39873a2738273527381732173a6536352763287a132a0a940974087a3a27352738173a073a37163717031 box27686_28_gram761_run0_eq (box27686_28_gram761_run32_eq)

def box27686_28_gram761 : Tree 12 := .close 43 0x92659574967352739753769295627632637192a096b896a392a3635276326371862132a086b961a5a67596a39873a2738273527381732173a6536352763287a132a0a940974087a3a27352738173a073a37163717031
private theorem box27686_28_gram761_checked : box27686_28_gram761.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram759_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram761_run (by decide +kernel)

def box27686_28_gram759 : Tree 12 := .split 24 0x9610a6756052763261a55273a653635232a0a273527332a0a27332a0a94090a3a273a94090a387a175a154a1a471a031 3 7 (-20210692644388) box27686_28_gram760 box27686_28_gram761
private theorem box27686_28_gram759_checked : box27686_28_gram759.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram758_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram759_run box27686_28_gram759_left_eq box27686_28_gram759_right_eq box27686_28_gram760_checked box27686_28_gram761_checked

private def box27686_28_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram758_right.bind (run row27686Orientation.signs 31 0x529696a35273a65395439562635275a15471a37163715371437196a092a032a0a940a67575a371a390a3a2735273a173605275a173a1a471a371a431a031))).map Grid.toRows)
private def box27686_28_gram762_run0 : Option (Grid 12) := box27686_28_gram762_run0Rows.map Grid.ofRows
private theorem box27686_28_gram762_run0_eq : (box27686_28_gram758_right.bind (run row27686Orientation.signs 31 0x529696a35273a65395439562635275a15471a37163715371437196a092a032a0a940a67575a371a390a3a2735273a173605275a173a1a471a371a431a031)) = box27686_28_gram762_run0 := by decide +kernel

private theorem box27686_28_gram762_run : box27686_28_gram758_right.bind (run row27686Orientation.signs 31 0x529696a35273a65395439562635275a15471a37163715371437196a092a032a0a940a67575a371a390a3a2735273a173605275a173a1a471a371a431a031) = box27686_28_gram762_run0 :=
  box27686_28_gram762_run0_eq

def box27686_28_gram762 : Tree 12 := .close 31 0x529696a35273a65395439562635275a15471a37163715371437196a092a032a0a940a67575a371a390a3a2735273a173605275a173a1a471a371a431a031
private theorem box27686_28_gram762_checked : box27686_28_gram762.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram758_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram762_run (by decide +kernel)

def box27686_28_gram758 : Tree 12 := .split 27 0x5273a940984063206052a47184719731a03150314031327087a380a384935273a173a07398539543914375a15471a371537143717031 1 10 (150917896397426) box27686_28_gram759 box27686_28_gram762
private theorem box27686_28_gram758_checked : box27686_28_gram758.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram757_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram758_run box27686_28_gram758_left_eq box27686_28_gram758_right_eq box27686_28_gram759_checked box27686_28_gram762_checked

private def box27686_28_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram757_right.bind (run row27686Orientation.signs 32 0x5296957492a3a2735273a95397539562965292a032a0a9409540961061a592a390a3a2735273a65363526052547132a0a940957475a350a3a2735273a471547153719741a0315031403132a06320321075a3a273a1732173a0739143a3715371437170312130))).map Grid.toRows)
private def box27686_28_gram763_run0 : Option (Grid 12) := box27686_28_gram763_run0Rows.map Grid.ofRows
private theorem box27686_28_gram763_run0_eq : (box27686_28_gram757_right.bind (run row27686Orientation.signs 32 0x5296957492a3a2735273a95397539562965292a032a0a9409540961061a592a390a3a2735273a65363526052547132a0a940957475a350a3a2735273a471547153719741a0315031403132a06320321075a3a273a1732173a0739143a3715371437170312130)) = box27686_28_gram763_run0 := by decide +kernel

private def box27686_28_gram763_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram763_run0.bind (run row27686Orientation.signs 19 0x5296957492a3a2735273a95397539562965292a032a0a9409540961061a592a390a3a2735273))).map Grid.toRows)
private def box27686_28_gram763_run32 : Option (Grid 12) := box27686_28_gram763_run32Rows.map Grid.ofRows
private theorem box27686_28_gram763_run32_eq : (box27686_28_gram763_run0.bind (run row27686Orientation.signs 19 0x5296957492a3a2735273a95397539562965292a032a0a9409540961061a592a390a3a2735273)) = box27686_28_gram763_run32 := by decide +kernel

private theorem box27686_28_gram763_run : box27686_28_gram757_right.bind (run row27686Orientation.signs 51 0x5296957492a3a2735273a95397539562965292a032a0a9409540961061a592a390a3a2735273a65363526052547132a0a940957475a350a3a2735273a471547153719741a0315031403132a06320321075a3a273a1732173a0739143a3715371437170312130) = box27686_28_gram763_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x5296957492a3a2735273a95397539562965292a032a0a9409540961061a592a390a3a2735273a65363526052547132a0a940957475a350a3a2735273a471547153719741a0315031403132a06320321075a3a273a1732173a0739143a3715371437170312130 box27686_28_gram763_run0_eq (box27686_28_gram763_run32_eq)

def box27686_28_gram763 : Tree 12 := .close 51 0x5296957492a3a2735273a95397539562965292a032a0a9409540961061a592a390a3a2735273a65363526052547132a0a940957475a350a3a2735273a471547153719741a0315031403132a06320321075a3a273a1732173a0739143a3715371437170312130
private theorem box27686_28_gram763_checked : box27686_28_gram763.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram757_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram763_run (by decide +kernel)

def box27686_28_gram757 : Tree 12 := .split 5 0xa031327075a3a3717031 1 7 (-85142843986939) box27686_28_gram758 box27686_28_gram763
theorem box27686_28_gram757_checked : box27686_28_gram757.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram756_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram757_run box27686_28_gram757_left_eq box27686_28_gram757_right_eq box27686_28_gram758_checked box27686_28_gram763_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
