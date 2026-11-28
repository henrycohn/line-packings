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
private def box27686_26_gram2190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2189_left.bind (run row27686Orientation.signs 27 0x32a061a5a273a653635232a0a273527376a2537132a0a940974075a3a27363725371a0314031321043a775a32173a072a37170312130))).map Grid.toRows)
private def box27686_26_gram2190_run0 : Option (Grid 12) := box27686_26_gram2190_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2190_run0_eq : (box27686_26_gram2189_left.bind (run row27686Orientation.signs 27 0x32a061a5a273a653635232a0a273527376a2537132a0a940974075a3a27363725371a0314031321043a775a32173a072a37170312130)) = box27686_26_gram2190_run0 := by decide +kernel

private theorem box27686_26_gram2190_run : box27686_26_gram2189_left.bind (run row27686Orientation.signs 27 0x32a061a5a273a653635232a0a273527376a2537132a0a940974075a3a27363725371a0314031321043a775a32173a072a37170312130) = box27686_26_gram2190_run0 :=
  box27686_26_gram2190_run0_eq

private def box27686_26_gram2190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2190_run0 0 0 1 10 (152183712950925) false).map Grid.toRows)
private def box27686_26_gram2190_left : Option (Grid 12) := box27686_26_gram2190_leftRows.map Grid.ofRows
private theorem box27686_26_gram2190_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2190_run0 0 0 1 10 (152183712950925) false = box27686_26_gram2190_left := by decide +kernel

private def box27686_26_gram2190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2190_run0 0 0 1 10 (152183712950925) true).map Grid.toRows)
private def box27686_26_gram2190_right : Option (Grid 12) := box27686_26_gram2190_rightRows.map Grid.ofRows
private theorem box27686_26_gram2190_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2190_run0 0 0 1 10 (152183712950925) true = box27686_26_gram2190_right := by decide +kernel

private def box27686_26_gram2191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2190_left.bind (run row27686Orientation.signs 3 0x2130217354a1))).map Grid.toRows)
private def box27686_26_gram2191_run0 : Option (Grid 12) := box27686_26_gram2191_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2191_run0_eq : (box27686_26_gram2190_left.bind (run row27686Orientation.signs 3 0x2130217354a1)) = box27686_26_gram2191_run0 := by decide +kernel

private theorem box27686_26_gram2191_run : box27686_26_gram2190_left.bind (run row27686Orientation.signs 3 0x2130217354a1) = box27686_26_gram2191_run0 :=
  box27686_26_gram2191_run0_eq

private def box27686_26_gram2191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2191_run0 0 0 1 7 (-38946335238856) false).map Grid.toRows)
private def box27686_26_gram2191_left : Option (Grid 12) := box27686_26_gram2191_leftRows.map Grid.ofRows
private theorem box27686_26_gram2191_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2191_run0 0 0 1 7 (-38946335238856) false = box27686_26_gram2191_left := by decide +kernel

private def box27686_26_gram2191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2191_run0 0 0 1 7 (-38946335238856) true).map Grid.toRows)
private def box27686_26_gram2191_right : Option (Grid 12) := box27686_26_gram2191_rightRows.map Grid.ofRows
private theorem box27686_26_gram2191_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2191_run0 0 0 1 7 (-38946335238856) true = box27686_26_gram2191_right := by decide +kernel

private def box27686_26_gram2192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2191_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_26_gram2192_run0 : Option (Grid 12) := box27686_26_gram2192_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2192_run0_eq : (box27686_26_gram2191_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_26_gram2192_run0 := by decide +kernel

private theorem box27686_26_gram2192_run : box27686_26_gram2191_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_26_gram2192_run0 :=
  box27686_26_gram2192_run0_eq

private def box27686_26_gram2192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2192_run0 0 0 3 7 (49586486333752) false).map Grid.toRows)
private def box27686_26_gram2192_left : Option (Grid 12) := box27686_26_gram2192_leftRows.map Grid.ofRows
private theorem box27686_26_gram2192_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2192_run0 0 0 3 7 (49586486333752) false = box27686_26_gram2192_left := by decide +kernel

private def box27686_26_gram2192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2192_run0 0 0 3 7 (49586486333752) true).map Grid.toRows)
private def box27686_26_gram2192_right : Option (Grid 12) := box27686_26_gram2192_rightRows.map Grid.ofRows
private theorem box27686_26_gram2192_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2192_run0 0 0 3 7 (49586486333752) true = box27686_26_gram2192_right := by decide +kernel

private def box27686_26_gram2193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2192_left.bind (run row27686Orientation.signs 32 0xa273827381732173537132a0a940957475a390a3a273a07387a15371705132a0a940617590a3a273507391434031762132a0a94043a787a375a32173a073a072a371537143717031))).map Grid.toRows)
private def box27686_26_gram2193_run0 : Option (Grid 12) := box27686_26_gram2193_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2193_run0_eq : (box27686_26_gram2192_left.bind (run row27686Orientation.signs 32 0xa273827381732173537132a0a940957475a390a3a273a07387a15371705132a0a940617590a3a273507391434031762132a0a94043a787a375a32173a073a072a371537143717031)) = box27686_26_gram2193_run0 := by decide +kernel

private def box27686_26_gram2193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2193_run0.bind (run row27686Orientation.signs 4 0xa273827381732173))).map Grid.toRows)
private def box27686_26_gram2193_run32 : Option (Grid 12) := box27686_26_gram2193_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2193_run32_eq : (box27686_26_gram2193_run0.bind (run row27686Orientation.signs 4 0xa273827381732173)) = box27686_26_gram2193_run32 := by decide +kernel

private theorem box27686_26_gram2193_run : box27686_26_gram2192_left.bind (run row27686Orientation.signs 36 0xa273827381732173537132a0a940957475a390a3a273a07387a15371705132a0a940617590a3a273507391434031762132a0a94043a787a375a32173a073a072a371537143717031) = box27686_26_gram2193_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0xa273827381732173537132a0a940957475a390a3a273a07387a15371705132a0a940617590a3a273507391434031762132a0a94043a787a375a32173a073a072a371537143717031 box27686_26_gram2193_run0_eq (box27686_26_gram2193_run32_eq)

private def box27686_26_gram2193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2193_run32 0 0 1 10 (146524557457807) false).map Grid.toRows)
private def box27686_26_gram2193_left : Option (Grid 12) := box27686_26_gram2193_leftRows.map Grid.ofRows
private theorem box27686_26_gram2193_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2193_run32 0 0 1 10 (146524557457807) false = box27686_26_gram2193_left := by decide +kernel

private def box27686_26_gram2193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2193_run32 0 0 1 10 (146524557457807) true).map Grid.toRows)
private def box27686_26_gram2193_right : Option (Grid 12) := box27686_26_gram2193_rightRows.map Grid.ofRows
private theorem box27686_26_gram2193_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2193_run32 0 0 1 10 (146524557457807) true = box27686_26_gram2193_right := by decide +kernel

private def box27686_26_gram2194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2193_left.bind (run row27686Orientation.signs 15 0x8573862192a032a0a940914084a7a051403143a761a5507375a1a471a621))).map Grid.toRows)
private def box27686_26_gram2194_run0 : Option (Grid 12) := box27686_26_gram2194_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2194_run0_eq : (box27686_26_gram2193_left.bind (run row27686Orientation.signs 15 0x8573862192a032a0a940914084a7a051403143a761a5507375a1a471a621)) = box27686_26_gram2194_run0 := by decide +kernel

private theorem box27686_26_gram2194_run : box27686_26_gram2193_left.bind (run row27686Orientation.signs 15 0x8573862192a032a0a940914084a7a051403143a761a5507375a1a471a621) = box27686_26_gram2194_run0 :=
  box27686_26_gram2194_run0_eq

private def box27686_26_gram2194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2194_run0 0 0 1 7 (-44578356807120) false).map Grid.toRows)
private def box27686_26_gram2194_left : Option (Grid 12) := box27686_26_gram2194_leftRows.map Grid.ofRows
private theorem box27686_26_gram2194_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2194_run0 0 0 1 7 (-44578356807120) false = box27686_26_gram2194_left := by decide +kernel

private def box27686_26_gram2194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2194_run0 0 0 1 7 (-44578356807120) true).map Grid.toRows)
private def box27686_26_gram2194_right : Option (Grid 12) := box27686_26_gram2194_rightRows.map Grid.ofRows
private theorem box27686_26_gram2194_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2194_run0 0 0 1 7 (-44578356807120) true = box27686_26_gram2194_right := by decide +kernel

private def box27686_26_gram2195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2194_left.bind (run row27686Orientation.signs 32 0x61b8b19898b6b17661a5b175b794b19398a2b792b162967182619731a6218621762192a0a94086b998b6b29696756175b384a2732173a07398539753954391439043a07275a19671a4715471a371537143717051973170317621))).map Grid.toRows)
private def box27686_26_gram2195_run0 : Option (Grid 12) := box27686_26_gram2195_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2195_run0_eq : (box27686_26_gram2194_left.bind (run row27686Orientation.signs 32 0x61b8b19898b6b17661a5b175b794b19398a2b792b162967182619731a6218621762192a0a94086b998b6b29696756175b384a2732173a07398539753954391439043a07275a19671a4715471a371537143717051973170317621)) = box27686_26_gram2195_run0 := by decide +kernel

private def box27686_26_gram2195_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2195_run0.bind (run row27686Orientation.signs 13 0x61b8b19898b6b17661a5b175b794b19398a2b792b16296718261))).map Grid.toRows)
private def box27686_26_gram2195_run32 : Option (Grid 12) := box27686_26_gram2195_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2195_run32_eq : (box27686_26_gram2195_run0.bind (run row27686Orientation.signs 13 0x61b8b19898b6b17661a5b175b794b19398a2b792b16296718261)) = box27686_26_gram2195_run32 := by decide +kernel

private theorem box27686_26_gram2195_run : box27686_26_gram2194_left.bind (run row27686Orientation.signs 45 0x61b8b19898b6b17661a5b175b794b19398a2b792b162967182619731a6218621762192a0a94086b998b6b29696756175b384a2732173a07398539753954391439043a07275a19671a4715471a371537143717051973170317621) = box27686_26_gram2195_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x61b8b19898b6b17661a5b175b794b19398a2b792b162967182619731a6218621762192a0a94086b998b6b29696756175b384a2732173a07398539753954391439043a07275a19671a4715471a371537143717051973170317621 box27686_26_gram2195_run0_eq (box27686_26_gram2195_run32_eq)

def box27686_26_gram2195 : Tree 12 := .close 45 0x61b8b19898b6b17661a5b175b794b19398a2b792b162967182619731a6218621762192a0a94086b998b6b29696756175b384a2732173a07398539753954391439043a07275a19671a4715471a371537143717051973170317621
private theorem box27686_26_gram2195_checked : box27686_26_gram2195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2194_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2195_run (by decide +kernel)

private def box27686_26_gram2196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2194_right.bind (run row27686Orientation.signs 27 0x63b996b8b39898b698539543967154716371537197318621762186b998b6617598539543914375a154a19671a4715371437197317621))).map Grid.toRows)
private def box27686_26_gram2196_run0 : Option (Grid 12) := box27686_26_gram2196_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2196_run0_eq : (box27686_26_gram2194_right.bind (run row27686Orientation.signs 27 0x63b996b8b39898b698539543967154716371537197318621762186b998b6617598539543914375a154a19671a4715371437197317621)) = box27686_26_gram2196_run0 := by decide +kernel

private theorem box27686_26_gram2196_run : box27686_26_gram2194_right.bind (run row27686Orientation.signs 27 0x63b996b8b39898b698539543967154716371537197318621762186b998b6617598539543914375a154a19671a4715371437197317621) = box27686_26_gram2196_run0 :=
  box27686_26_gram2196_run0_eq

def box27686_26_gram2196 : Tree 12 := .close 27 0x63b996b8b39898b698539543967154716371537197318621762186b998b6617598539543914375a154a19671a4715371437197317621
private theorem box27686_26_gram2196_checked : box27686_26_gram2196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2194_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2196_run (by decide +kernel)

def box27686_26_gram2194 : Tree 12 := .split 15 0x8573862192a032a0a940914084a7a051403143a761a5507375a1a471a621 1 7 (-44578356807120) box27686_26_gram2195 box27686_26_gram2196
private theorem box27686_26_gram2194_checked : box27686_26_gram2194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2193_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2194_run box27686_26_gram2194_left_eq box27686_26_gram2194_right_eq box27686_26_gram2195_checked box27686_26_gram2196_checked

private def box27686_26_gram2197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2193_right.bind (run row27686Orientation.signs 32 0x6431649063b960a996b8b39898b661a590a398a2605282a19671647197315031a6218621762192a0a940914086b998b661a590a3a273827352738173217397539543914398a287a1967153719731a0314031a6218621762192a032a0a940914043a761a587a390a3a27381739753954387a175a154a182a1a471a371a031a621))).map Grid.toRows)
private def box27686_26_gram2197_run0 : Option (Grid 12) := box27686_26_gram2197_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2197_run0_eq : (box27686_26_gram2193_right.bind (run row27686Orientation.signs 32 0x6431649063b960a996b8b39898b661a590a398a2605282a19671647197315031a6218621762192a0a940914086b998b661a590a3a273827352738173217397539543914398a287a1967153719731a0314031a6218621762192a032a0a940914043a761a587a390a3a27381739753954387a175a154a182a1a471a371a031a621)) = box27686_26_gram2197_run0 := by decide +kernel

private def box27686_26_gram2197_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2197_run0.bind (run row27686Orientation.signs 32 0x6431649063b960a996b8b39898b661a590a398a2605282a19671647197315031a6218621762192a0a940914086b998b661a590a3a27382735273817321739753))).map Grid.toRows)
private def box27686_26_gram2197_run32 : Option (Grid 12) := box27686_26_gram2197_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2197_run32_eq : (box27686_26_gram2197_run0.bind (run row27686Orientation.signs 32 0x6431649063b960a996b8b39898b661a590a398a2605282a19671647197315031a6218621762192a0a940914086b998b661a590a3a27382735273817321739753)) = box27686_26_gram2197_run32 := by decide +kernel

private theorem box27686_26_gram2197_run : box27686_26_gram2193_right.bind (run row27686Orientation.signs 64 0x6431649063b960a996b8b39898b661a590a398a2605282a19671647197315031a6218621762192a0a940914086b998b661a590a3a273827352738173217397539543914398a287a1967153719731a0314031a6218621762192a032a0a940914043a761a587a390a3a27381739753954387a175a154a182a1a471a371a031a621) = box27686_26_gram2197_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x6431649063b960a996b8b39898b661a590a398a2605282a19671647197315031a6218621762192a0a940914086b998b661a590a3a273827352738173217397539543914398a287a1967153719731a0314031a6218621762192a032a0a940914043a761a587a390a3a27381739753954387a175a154a182a1a471a371a031a621 box27686_26_gram2197_run0_eq (box27686_26_gram2197_run32_eq)

def box27686_26_gram2197 : Tree 12 := .close 64 0x6431649063b960a996b8b39898b661a590a398a2605282a19671647197315031a6218621762192a0a940914086b998b661a590a3a273827352738173217397539543914398a287a1967153719731a0314031a6218621762192a032a0a940914043a761a587a390a3a27381739753954387a175a154a182a1a471a371a031a621
private theorem box27686_26_gram2197_checked : box27686_26_gram2197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2193_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2197_run (by decide +kernel)

def box27686_26_gram2193 : Tree 12 := .split 36 0xa273827381732173537132a0a940957475a390a3a273a07387a15371705132a0a940617590a3a273507391434031762132a0a94043a787a375a32173a073a072a371537143717031 1 10 (146524557457807) box27686_26_gram2194 box27686_26_gram2197
private theorem box27686_26_gram2193_checked : box27686_26_gram2193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2192_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2193_run box27686_26_gram2193_left_eq box27686_26_gram2193_right_eq box27686_26_gram2194_checked box27686_26_gram2197_checked

private def box27686_26_gram2198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2192_right.bind (run row27686Orientation.signs 32 0xa27382738173217387a1705132a0a940617590a3a273a0735073762132a0a94090a3a2737051403132a0a940957487a3a2732173a07350739143a072a371537143717031))).map Grid.toRows)
private def box27686_26_gram2198_run0 : Option (Grid 12) := box27686_26_gram2198_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2198_run0_eq : (box27686_26_gram2192_right.bind (run row27686Orientation.signs 32 0xa27382738173217387a1705132a0a940617590a3a273a0735073762132a0a94090a3a2737051403132a0a940957487a3a2732173a07350739143a072a371537143717031)) = box27686_26_gram2198_run0 := by decide +kernel

private def box27686_26_gram2198_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2198_run0.bind (run row27686Orientation.signs 2 0xa2738273))).map Grid.toRows)
private def box27686_26_gram2198_run32 : Option (Grid 12) := box27686_26_gram2198_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2198_run32_eq : (box27686_26_gram2198_run0.bind (run row27686Orientation.signs 2 0xa2738273)) = box27686_26_gram2198_run32 := by decide +kernel

private theorem box27686_26_gram2198_run : box27686_26_gram2192_right.bind (run row27686Orientation.signs 34 0xa27382738173217387a1705132a0a940617590a3a273a0735073762132a0a94090a3a2737051403132a0a940957487a3a2732173a07350739143a072a371537143717031) = box27686_26_gram2198_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xa27382738173217387a1705132a0a940617590a3a273a0735073762132a0a94090a3a2737051403132a0a940957487a3a2732173a07350739143a072a371537143717031 box27686_26_gram2198_run0_eq (box27686_26_gram2198_run32_eq)

private def box27686_26_gram2198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2198_run32 0 0 1 10 (146524557457807) false).map Grid.toRows)
private def box27686_26_gram2198_left : Option (Grid 12) := box27686_26_gram2198_leftRows.map Grid.ofRows
private theorem box27686_26_gram2198_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2198_run32 0 0 1 10 (146524557457807) false = box27686_26_gram2198_left := by decide +kernel

private def box27686_26_gram2198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2198_run32 0 0 1 10 (146524557457807) true).map Grid.toRows)
private def box27686_26_gram2198_right : Option (Grid 12) := box27686_26_gram2198_rightRows.map Grid.ofRows
private theorem box27686_26_gram2198_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2198_run32 0 0 1 10 (146524557457807) true = box27686_26_gram2198_right := by decide +kernel

private def box27686_26_gram2199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2198_left.bind (run row27686Orientation.signs 20 0x32a09140a051862161a58573a273827381732173507387a132a0a05170515031537175a182a1a621))).map Grid.toRows)
private def box27686_26_gram2199_run0 : Option (Grid 12) := box27686_26_gram2199_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2199_run0_eq : (box27686_26_gram2198_left.bind (run row27686Orientation.signs 20 0x32a09140a051862161a58573a273827381732173507387a132a0a05170515031537175a182a1a621)) = box27686_26_gram2199_run0 := by decide +kernel

private theorem box27686_26_gram2199_run : box27686_26_gram2198_left.bind (run row27686Orientation.signs 20 0x32a09140a051862161a58573a273827381732173507387a132a0a05170515031537175a182a1a621) = box27686_26_gram2199_run0 :=
  box27686_26_gram2199_run0_eq

private def box27686_26_gram2199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2199_run0 0 0 1 7 (-44578356807120) false).map Grid.toRows)
private def box27686_26_gram2199_left : Option (Grid 12) := box27686_26_gram2199_leftRows.map Grid.ofRows
private theorem box27686_26_gram2199_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2199_run0 0 0 1 7 (-44578356807120) false = box27686_26_gram2199_left := by decide +kernel

private def box27686_26_gram2199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2199_run0 0 0 1 7 (-44578356807120) true).map Grid.toRows)
private def box27686_26_gram2199_right : Option (Grid 12) := box27686_26_gram2199_rightRows.map Grid.ofRows
private theorem box27686_26_gram2199_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2199_run0 0 0 1 7 (-44578356807120) true = box27686_26_gram2199_right := by decide +kernel

private def box27686_26_gram2200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2199_left.bind (run row27686Orientation.signs 32 0xb19898b681b6b186b17661a5b175b193b5738173b792b781967186719731a621762192a0984086b9b39884a798b6b29696756175b79487a392a380a3b193a27381732173a073807398539753954391439043a072b16275a19671a4715471a371537143717051973170317621))).map Grid.toRows)
private def box27686_26_gram2200_run0 : Option (Grid 12) := box27686_26_gram2200_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2200_run0_eq : (box27686_26_gram2199_left.bind (run row27686Orientation.signs 32 0xb19898b681b6b186b17661a5b175b193b5738173b792b781967186719731a621762192a0984086b9b39884a798b6b29696756175b79487a392a380a3b193a27381732173a073807398539753954391439043a072b16275a19671a4715471a371537143717051973170317621)) = box27686_26_gram2200_run0 := by decide +kernel

private def box27686_26_gram2200_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2200_run0.bind (run row27686Orientation.signs 22 0xb19898b681b6b186b17661a5b175b193b5738173b792b781967186719731a621762192a0984086b9b39884a7))).map Grid.toRows)
private def box27686_26_gram2200_run32 : Option (Grid 12) := box27686_26_gram2200_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2200_run32_eq : (box27686_26_gram2200_run0.bind (run row27686Orientation.signs 22 0xb19898b681b6b186b17661a5b175b193b5738173b792b781967186719731a621762192a0984086b9b39884a7)) = box27686_26_gram2200_run32 := by decide +kernel

private theorem box27686_26_gram2200_run : box27686_26_gram2199_left.bind (run row27686Orientation.signs 54 0xb19898b681b6b186b17661a5b175b193b5738173b792b781967186719731a621762192a0984086b9b39884a798b6b29696756175b79487a392a380a3b193a27381732173a073807398539753954391439043a072b16275a19671a4715471a371537143717051973170317621) = box27686_26_gram2200_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0xb19898b681b6b186b17661a5b175b193b5738173b792b781967186719731a621762192a0984086b9b39884a798b6b29696756175b79487a392a380a3b193a27381732173a073807398539753954391439043a072b16275a19671a4715471a371537143717051973170317621 box27686_26_gram2200_run0_eq (box27686_26_gram2200_run32_eq)

def box27686_26_gram2200 : Tree 12 := .close 54 0xb19898b681b6b186b17661a5b175b193b5738173b792b781967186719731a621762192a0984086b9b39884a798b6b29696756175b79487a392a380a3b193a27381732173a073807398539753954391439043a072b16275a19671a4715471a371537143717051973170317621
private theorem box27686_26_gram2200_checked : box27686_26_gram2200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2199_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2200_run (by decide +kernel)

private def box27686_26_gram2201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2199_right.bind (run row27686Orientation.signs 24 0x63b996b8b39898b696718621762186b921a798b6967563756175985397539543914375a154a1a4715471537143717621))).map Grid.toRows)
private def box27686_26_gram2201_run0 : Option (Grid 12) := box27686_26_gram2201_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2201_run0_eq : (box27686_26_gram2199_right.bind (run row27686Orientation.signs 24 0x63b996b8b39898b696718621762186b921a798b6967563756175985397539543914375a154a1a4715471537143717621)) = box27686_26_gram2201_run0 := by decide +kernel

private theorem box27686_26_gram2201_run : box27686_26_gram2199_right.bind (run row27686Orientation.signs 24 0x63b996b8b39898b696718621762186b921a798b6967563756175985397539543914375a154a1a4715471537143717621) = box27686_26_gram2201_run0 :=
  box27686_26_gram2201_run0_eq

def box27686_26_gram2201 : Tree 12 := .close 24 0x63b996b8b39898b696718621762186b921a798b6967563756175985397539543914375a154a1a4715471537143717621
private theorem box27686_26_gram2201_checked : box27686_26_gram2201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2199_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2201_run (by decide +kernel)

def box27686_26_gram2199 : Tree 12 := .split 20 0x32a09140a051862161a58573a273827381732173507387a132a0a05170515031537175a182a1a621 1 7 (-44578356807120) box27686_26_gram2200 box27686_26_gram2201
private theorem box27686_26_gram2199_checked : box27686_26_gram2199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2198_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2199_run box27686_26_gram2199_left_eq box27686_26_gram2199_right_eq box27686_26_gram2200_checked box27686_26_gram2201_checked

private def box27686_26_gram2202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2198_right.bind (run row27686Orientation.signs 32 0xb3a6ba86637575a3a6738673a653a382a37276328261632132a086b963b996b8b39821a798b661a5a2738273217398a281a2ba92a07282a19671a051705197315031a6218621762192a032a0a940914086b921a798b6b29661a590a3a273827381732173a073507397539543914398a287a182a196715371705197314031a6218621762192a032a0a940914043a721a761a587a390a3a2738173a07350739753954387a175a154a182a1a471a371a621))).map Grid.toRows)
private def box27686_26_gram2202_run0 : Option (Grid 12) := box27686_26_gram2202_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2202_run0_eq : (box27686_26_gram2198_right.bind (run row27686Orientation.signs 32 0xb3a6ba86637575a3a6738673a653a382a37276328261632132a086b963b996b8b39821a798b661a5a2738273217398a281a2ba92a07282a19671a051705197315031a6218621762192a032a0a940914086b921a798b6b29661a590a3a273827381732173a073507397539543914398a287a182a196715371705197314031a6218621762192a032a0a940914043a721a761a587a390a3a2738173a07350739753954387a175a154a182a1a471a371a621)) = box27686_26_gram2202_run0 := by decide +kernel

private def box27686_26_gram2202_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2202_run0.bind (run row27686Orientation.signs 32 0xb3a6ba86637575a3a6738673a653a382a37276328261632132a086b963b996b8b39821a798b661a5a2738273217398a281a2ba92a07282a19671a051705197315031a6218621762192a032a0a940914086b921a798b6b29661a590a3a273827381732173a073507397539543914398a2))).map Grid.toRows)
private def box27686_26_gram2202_run32 : Option (Grid 12) := box27686_26_gram2202_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2202_run32_eq : (box27686_26_gram2202_run0.bind (run row27686Orientation.signs 32 0xb3a6ba86637575a3a6738673a653a382a37276328261632132a086b963b996b8b39821a798b661a5a2738273217398a281a2ba92a07282a19671a051705197315031a6218621762192a032a0a940914086b921a798b6b29661a590a3a273827381732173a073507397539543914398a2)) = box27686_26_gram2202_run32 := by decide +kernel

private def box27686_26_gram2202_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2202_run32.bind (run row27686Orientation.signs 24 0xb3a6ba86637575a3a6738673a653a382a37276328261632132a086b963b996b8b39821a798b661a5a2738273217398a2))).map Grid.toRows)
private def box27686_26_gram2202_run64 : Option (Grid 12) := box27686_26_gram2202_run64Rows.map Grid.ofRows
private theorem box27686_26_gram2202_run64_eq : (box27686_26_gram2202_run32.bind (run row27686Orientation.signs 24 0xb3a6ba86637575a3a6738673a653a382a37276328261632132a086b963b996b8b39821a798b661a5a2738273217398a2)) = box27686_26_gram2202_run64 := by decide +kernel

private theorem box27686_26_gram2202_run : box27686_26_gram2198_right.bind (run row27686Orientation.signs 88 0xb3a6ba86637575a3a6738673a653a382a37276328261632132a086b963b996b8b39821a798b661a5a2738273217398a281a2ba92a07282a19671a051705197315031a6218621762192a032a0a940914086b921a798b6b29661a590a3a273827381732173a073507397539543914398a287a182a196715371705197314031a6218621762192a032a0a940914043a721a761a587a390a3a2738173a07350739753954387a175a154a182a1a471a371a621) = box27686_26_gram2202_run64 :=
  run_from_eq row27686Orientation.signs 32 56 0xb3a6ba86637575a3a6738673a653a382a37276328261632132a086b963b996b8b39821a798b661a5a2738273217398a281a2ba92a07282a19671a051705197315031a6218621762192a032a0a940914086b921a798b6b29661a590a3a273827381732173a073507397539543914398a287a182a196715371705197314031a6218621762192a032a0a940914043a721a761a587a390a3a2738173a07350739753954387a175a154a182a1a471a371a621 box27686_26_gram2202_run0_eq (run_from_eq row27686Orientation.signs 32 24 0xb3a6ba86637575a3a6738673a653a382a37276328261632132a086b963b996b8b39821a798b661a5a2738273217398a281a2ba92a07282a19671a051705197315031a6218621762192a032a0a940914086b921a798b6b29661a590a3a273827381732173a073507397539543914398a2 box27686_26_gram2202_run32_eq (box27686_26_gram2202_run64_eq))

def box27686_26_gram2202 : Tree 12 := .close 88 0xb3a6ba86637575a3a6738673a653a382a37276328261632132a086b963b996b8b39821a798b661a5a2738273217398a281a2ba92a07282a19671a051705197315031a6218621762192a032a0a940914086b921a798b6b29661a590a3a273827381732173a073507397539543914398a287a182a196715371705197314031a6218621762192a032a0a940914043a721a761a587a390a3a2738173a07350739753954387a175a154a182a1a471a371a621
private theorem box27686_26_gram2202_checked : box27686_26_gram2202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2198_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2202_run (by decide +kernel)

def box27686_26_gram2198 : Tree 12 := .split 34 0xa27382738173217387a1705132a0a940617590a3a273a0735073762132a0a94090a3a2737051403132a0a940957487a3a2732173a07350739143a072a371537143717031 1 10 (146524557457807) box27686_26_gram2199 box27686_26_gram2202
private theorem box27686_26_gram2198_checked : box27686_26_gram2198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2192_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2198_run box27686_26_gram2198_left_eq box27686_26_gram2198_right_eq box27686_26_gram2199_checked box27686_26_gram2202_checked

def box27686_26_gram2192 : Tree 12 := .split 2 0x75a1a471 3 7 (49586486333752) box27686_26_gram2193 box27686_26_gram2198
private theorem box27686_26_gram2192_checked : box27686_26_gram2192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2191_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2192_run box27686_26_gram2192_left_eq box27686_26_gram2192_right_eq box27686_26_gram2193_checked box27686_26_gram2198_checked

private def box27686_26_gram2203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2191_right.bind (run row27686Orientation.signs 32 0xb265b283b573b7637653b5627632b7816371b761b340b14063b9b3756175b294b764b264b0647621b490964021306475b06575a392a390a3b4936052b571647153715031762132a0a940213042a721a7b794b184b193b083a2738273527380739753b781b384957475a390a3b493b19332a0a940b38490a380a3a27381739753954391435371645153415041a031403132a084a743a76175957487a375a3a07287a1a4715471a37153714371754170317621))).map Grid.toRows)
private def box27686_26_gram2203_run0 : Option (Grid 12) := box27686_26_gram2203_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2203_run0_eq : (box27686_26_gram2191_right.bind (run row27686Orientation.signs 32 0xb265b283b573b7637653b5627632b7816371b761b340b14063b9b3756175b294b764b264b0647621b490964021306475b06575a392a390a3b4936052b571647153715031762132a0a940213042a721a7b794b184b193b083a2738273527380739753b781b384957475a390a3b493b19332a0a940b38490a380a3a27381739753954391435371645153415041a031403132a084a743a76175957487a375a3a07287a1a4715471a37153714371754170317621)) = box27686_26_gram2203_run0 := by decide +kernel

private def box27686_26_gram2203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2203_run0.bind (run row27686Orientation.signs 32 0xb265b283b573b7637653b5627632b7816371b761b340b14063b9b3756175b294b764b264b0647621b490964021306475b06575a392a390a3b4936052b571647153715031762132a0a940213042a721a7b794b184b193b083a2738273527380739753b781b384957475a390a3b493b19332a0))).map Grid.toRows)
private def box27686_26_gram2203_run32 : Option (Grid 12) := box27686_26_gram2203_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2203_run32_eq : (box27686_26_gram2203_run0.bind (run row27686Orientation.signs 32 0xb265b283b573b7637653b5627632b7816371b761b340b14063b9b3756175b294b764b264b0647621b490964021306475b06575a392a390a3b4936052b571647153715031762132a0a940213042a721a7b794b184b193b083a2738273527380739753b781b384957475a390a3b493b19332a0)) = box27686_26_gram2203_run32 := by decide +kernel

private def box27686_26_gram2203_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2203_run32.bind (run row27686Orientation.signs 25 0xb265b283b573b7637653b5627632b7816371b761b340b14063b9b3756175b294b764b264b0647621b490964021306475b065))).map Grid.toRows)
private def box27686_26_gram2203_run64 : Option (Grid 12) := box27686_26_gram2203_run64Rows.map Grid.ofRows
private theorem box27686_26_gram2203_run64_eq : (box27686_26_gram2203_run32.bind (run row27686Orientation.signs 25 0xb265b283b573b7637653b5627632b7816371b761b340b14063b9b3756175b294b764b264b0647621b490964021306475b065)) = box27686_26_gram2203_run64 := by decide +kernel

private theorem box27686_26_gram2203_run : box27686_26_gram2191_right.bind (run row27686Orientation.signs 89 0xb265b283b573b7637653b5627632b7816371b761b340b14063b9b3756175b294b764b264b0647621b490964021306475b06575a392a390a3b4936052b571647153715031762132a0a940213042a721a7b794b184b193b083a2738273527380739753b781b384957475a390a3b493b19332a0a940b38490a380a3a27381739753954391435371645153415041a031403132a084a743a76175957487a375a3a07287a1a4715471a37153714371754170317621) = box27686_26_gram2203_run64 :=
  run_from_eq row27686Orientation.signs 32 57 0xb265b283b573b7637653b5627632b7816371b761b340b14063b9b3756175b294b764b264b0647621b490964021306475b06575a392a390a3b4936052b571647153715031762132a0a940213042a721a7b794b184b193b083a2738273527380739753b781b384957475a390a3b493b19332a0a940b38490a380a3a27381739753954391435371645153415041a031403132a084a743a76175957487a375a3a07287a1a4715471a37153714371754170317621 box27686_26_gram2203_run0_eq (run_from_eq row27686Orientation.signs 32 25 0xb265b283b573b7637653b5627632b7816371b761b340b14063b9b3756175b294b764b264b0647621b490964021306475b06575a392a390a3b4936052b571647153715031762132a0a940213042a721a7b794b184b193b083a2738273527380739753b781b384957475a390a3b493b19332a0 box27686_26_gram2203_run32_eq (box27686_26_gram2203_run64_eq))

def box27686_26_gram2203 : Tree 12 := .close 89 0xb265b283b573b7637653b5627632b7816371b761b340b14063b9b3756175b294b764b264b0647621b490964021306475b06575a392a390a3b4936052b571647153715031762132a0a940213042a721a7b794b184b193b083a2738273527380739753b781b384957475a390a3b493b19332a0a940b38490a380a3a27381739753954391435371645153415041a031403132a084a743a76175957487a375a3a07287a1a4715471a37153714371754170317621
private theorem box27686_26_gram2203_checked : box27686_26_gram2203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2191_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2203_run (by decide +kernel)

def box27686_26_gram2191 : Tree 12 := .split 3 0x2130217354a1 1 7 (-38946335238856) box27686_26_gram2192 box27686_26_gram2203
private theorem box27686_26_gram2191_checked : box27686_26_gram2191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2190_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2191_run box27686_26_gram2191_left_eq box27686_26_gram2191_right_eq box27686_26_gram2192_checked box27686_26_gram2203_checked

private def box27686_26_gram2204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2190_right.bind (run row27686Orientation.signs 32 0xa653a382a63253718261a321632132a086b963b996b8b39821a798b661a596a375a371a321a3a273827381a2a0727051a031a6218621a321632132a0a940984086b963b984a721a798b661a5b38487a396a321a390a380a3b493a2738273507381a270a2a07287a180a17051a03150314031a6218621a321632132a0a940984063b984a743a721a761a59675b38497a387a396a395a375a321a390a380a3b493a27382735073975381a270a2a07287a180a1a471a371637153715341a03170314031a621762132a0a94084a743a781a721a76175b38487a395a375a371a321a390a3a2738273a07287a1a4715471a37153715341a03170314031762132a0a94084a743a781a721a7957487a375a371a321a390a3a27387a154a1a471a371a031))).map Grid.toRows)
private def box27686_26_gram2204_run0 : Option (Grid 12) := box27686_26_gram2204_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2204_run0_eq : (box27686_26_gram2190_right.bind (run row27686Orientation.signs 32 0xa653a382a63253718261a321632132a086b963b996b8b39821a798b661a596a375a371a321a3a273827381a2a0727051a031a6218621a321632132a0a940984086b963b984a721a798b661a5b38487a396a321a390a380a3b493a2738273507381a270a2a07287a180a17051a03150314031a6218621a321632132a0a940984063b984a743a721a761a59675b38497a387a396a395a375a321a390a380a3b493a27382735073975381a270a2a07287a180a1a471a371637153715341a03170314031a621762132a0a94084a743a781a721a76175b38487a395a375a371a321a390a3a2738273a07287a1a4715471a37153715341a03170314031762132a0a94084a743a781a721a7957487a375a371a321a390a3a27387a154a1a471a371a031)) = box27686_26_gram2204_run0 := by decide +kernel

private def box27686_26_gram2204_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2204_run0.bind (run row27686Orientation.signs 32 0xa653a382a63253718261a321632132a086b963b996b8b39821a798b661a596a375a371a321a3a273827381a2a0727051a031a6218621a321632132a0a940984086b963b984a721a798b661a5b38487a396a321a390a380a3b493a2738273507381a270a2a07287a180a17051a03150314031a6218621a321632132a0a940984063b984a743a721a761a59675b38497a387a396a395a375a321a390a380a3b493a27382735073975381a270a2a07287a180a1a471a371637153715341a03170314031a621762132a0a94084a743a781a721a76175b38487a395a375a371a321a3))).map Grid.toRows)
private def box27686_26_gram2204_run32 : Option (Grid 12) := box27686_26_gram2204_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2204_run32_eq : (box27686_26_gram2204_run0.bind (run row27686Orientation.signs 32 0xa653a382a63253718261a321632132a086b963b996b8b39821a798b661a596a375a371a321a3a273827381a2a0727051a031a6218621a321632132a0a940984086b963b984a721a798b661a5b38487a396a321a390a380a3b493a2738273507381a270a2a07287a180a17051a03150314031a6218621a321632132a0a940984063b984a743a721a761a59675b38497a387a396a395a375a321a390a380a3b493a27382735073975381a270a2a07287a180a1a471a371637153715341a03170314031a621762132a0a94084a743a781a721a76175b38487a395a375a371a321a3)) = box27686_26_gram2204_run32 := by decide +kernel

private def box27686_26_gram2204_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2204_run32.bind (run row27686Orientation.signs 32 0xa653a382a63253718261a321632132a086b963b996b8b39821a798b661a596a375a371a321a3a273827381a2a0727051a031a6218621a321632132a0a940984086b963b984a721a798b661a5b38487a396a321a390a380a3b493a2738273507381a270a2a07287a180a17051a03150314031a6218621a321632132a0a940984063b984a743a721a761a59675b38497a387a396a395a375a321a390a380a3b493))).map Grid.toRows)
private def box27686_26_gram2204_run64 : Option (Grid 12) := box27686_26_gram2204_run64Rows.map Grid.ofRows
private theorem box27686_26_gram2204_run64_eq : (box27686_26_gram2204_run32.bind (run row27686Orientation.signs 32 0xa653a382a63253718261a321632132a086b963b996b8b39821a798b661a596a375a371a321a3a273827381a2a0727051a031a6218621a321632132a0a940984086b963b984a721a798b661a5b38487a396a321a390a380a3b493a2738273507381a270a2a07287a180a17051a03150314031a6218621a321632132a0a940984063b984a743a721a761a59675b38497a387a396a395a375a321a390a380a3b493)) = box27686_26_gram2204_run64 := by decide +kernel

private def box27686_26_gram2204_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2204_run64.bind (run row27686Orientation.signs 32 0xa653a382a63253718261a321632132a086b963b996b8b39821a798b661a596a375a371a321a3a273827381a2a0727051a031a6218621a321632132a0a940984086b963b984a721a798b661a5b38487a396a321a390a380a3b493a27382735073))).map Grid.toRows)
private def box27686_26_gram2204_run96 : Option (Grid 12) := box27686_26_gram2204_run96Rows.map Grid.ofRows
private theorem box27686_26_gram2204_run96_eq : (box27686_26_gram2204_run64.bind (run row27686Orientation.signs 32 0xa653a382a63253718261a321632132a086b963b996b8b39821a798b661a596a375a371a321a3a273827381a2a0727051a031a6218621a321632132a0a940984086b963b984a721a798b661a5b38487a396a321a390a380a3b493a27382735073)) = box27686_26_gram2204_run96 := by decide +kernel

private def box27686_26_gram2204_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2204_run96.bind (run row27686Orientation.signs 16 0xa653a382a63253718261a321632132a086b963b996b8b39821a798b661a596a3))).map Grid.toRows)
private def box27686_26_gram2204_run128 : Option (Grid 12) := box27686_26_gram2204_run128Rows.map Grid.ofRows
private theorem box27686_26_gram2204_run128_eq : (box27686_26_gram2204_run96.bind (run row27686Orientation.signs 16 0xa653a382a63253718261a321632132a086b963b996b8b39821a798b661a596a3)) = box27686_26_gram2204_run128 := by decide +kernel

private theorem box27686_26_gram2204_run : box27686_26_gram2190_right.bind (run row27686Orientation.signs 144 0xa653a382a63253718261a321632132a086b963b996b8b39821a798b661a596a375a371a321a3a273827381a2a0727051a031a6218621a321632132a0a940984086b963b984a721a798b661a5b38487a396a321a390a380a3b493a2738273507381a270a2a07287a180a17051a03150314031a6218621a321632132a0a940984063b984a743a721a761a59675b38497a387a396a395a375a321a390a380a3b493a27382735073975381a270a2a07287a180a1a471a371637153715341a03170314031a621762132a0a94084a743a781a721a76175b38487a395a375a371a321a390a3a2738273a07287a1a4715471a37153715341a03170314031762132a0a94084a743a781a721a7957487a375a371a321a390a3a27387a154a1a471a371a031) = box27686_26_gram2204_run128 :=
  run_from_eq row27686Orientation.signs 32 112 0xa653a382a63253718261a321632132a086b963b996b8b39821a798b661a596a375a371a321a3a273827381a2a0727051a031a6218621a321632132a0a940984086b963b984a721a798b661a5b38487a396a321a390a380a3b493a2738273507381a270a2a07287a180a17051a03150314031a6218621a321632132a0a940984063b984a743a721a761a59675b38497a387a396a395a375a321a390a380a3b493a27382735073975381a270a2a07287a180a1a471a371637153715341a03170314031a621762132a0a94084a743a781a721a76175b38487a395a375a371a321a390a3a2738273a07287a1a4715471a37153715341a03170314031762132a0a94084a743a781a721a7957487a375a371a321a390a3a27387a154a1a471a371a031 box27686_26_gram2204_run0_eq (run_from_eq row27686Orientation.signs 32 80 0xa653a382a63253718261a321632132a086b963b996b8b39821a798b661a596a375a371a321a3a273827381a2a0727051a031a6218621a321632132a0a940984086b963b984a721a798b661a5b38487a396a321a390a380a3b493a2738273507381a270a2a07287a180a17051a03150314031a6218621a321632132a0a940984063b984a743a721a761a59675b38497a387a396a395a375a321a390a380a3b493a27382735073975381a270a2a07287a180a1a471a371637153715341a03170314031a621762132a0a94084a743a781a721a76175b38487a395a375a371a321a3 box27686_26_gram2204_run32_eq (run_from_eq row27686Orientation.signs 32 48 0xa653a382a63253718261a321632132a086b963b996b8b39821a798b661a596a375a371a321a3a273827381a2a0727051a031a6218621a321632132a0a940984086b963b984a721a798b661a5b38487a396a321a390a380a3b493a2738273507381a270a2a07287a180a17051a03150314031a6218621a321632132a0a940984063b984a743a721a761a59675b38497a387a396a395a375a321a390a380a3b493 box27686_26_gram2204_run64_eq (run_from_eq row27686Orientation.signs 32 16 0xa653a382a63253718261a321632132a086b963b996b8b39821a798b661a596a375a371a321a3a273827381a2a0727051a031a6218621a321632132a0a940984086b963b984a721a798b661a5b38487a396a321a390a380a3b493a27382735073 box27686_26_gram2204_run96_eq (box27686_26_gram2204_run128_eq))))

def box27686_26_gram2204 : Tree 12 := .close 144 0xa653a382a63253718261a321632132a086b963b996b8b39821a798b661a596a375a371a321a3a273827381a2a0727051a031a6218621a321632132a0a940984086b963b984a721a798b661a5b38487a396a321a390a380a3b493a2738273507381a270a2a07287a180a17051a03150314031a6218621a321632132a0a940984063b984a743a721a761a59675b38497a387a396a395a375a321a390a380a3b493a27382735073975381a270a2a07287a180a1a471a371637153715341a03170314031a621762132a0a94084a743a781a721a76175b38487a395a375a371a321a390a3a2738273a07287a1a4715471a37153715341a03170314031762132a0a94084a743a781a721a7957487a375a371a321a390a3a27387a154a1a471a371a031
private theorem box27686_26_gram2204_checked : box27686_26_gram2204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2190_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2204_run (by decide +kernel)

def box27686_26_gram2190 : Tree 12 := .split 27 0x32a061a5a273a653635232a0a273527376a2537132a0a940974075a3a27363725371a0314031321043a775a32173a072a37170312130 1 10 (152183712950925) box27686_26_gram2191 box27686_26_gram2204
theorem box27686_26_gram2190_checked : box27686_26_gram2190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2189_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2190_run box27686_26_gram2190_left_eq box27686_26_gram2190_right_eq box27686_26_gram2191_checked box27686_26_gram2204_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
