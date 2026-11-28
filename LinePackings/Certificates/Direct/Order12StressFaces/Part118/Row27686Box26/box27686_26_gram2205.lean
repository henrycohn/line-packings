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
private def box27686_26_gram2205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2189_right.bind (run row27686Orientation.signs 8 0x637232a0a27376536372a072a3717031))).map Grid.toRows)
private def box27686_26_gram2205_run0 : Option (Grid 12) := box27686_26_gram2205_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2205_run0_eq : (box27686_26_gram2189_right.bind (run row27686Orientation.signs 8 0x637232a0a27376536372a072a3717031)) = box27686_26_gram2205_run0 := by decide +kernel

private theorem box27686_26_gram2205_run : box27686_26_gram2189_right.bind (run row27686Orientation.signs 8 0x637232a0a27376536372a072a3717031) = box27686_26_gram2205_run0 :=
  box27686_26_gram2205_run0_eq

private def box27686_26_gram2205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2205_run0 0 0 1 10 (152183712950925) false).map Grid.toRows)
private def box27686_26_gram2205_left : Option (Grid 12) := box27686_26_gram2205_leftRows.map Grid.ofRows
private theorem box27686_26_gram2205_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2205_run0 0 0 1 10 (152183712950925) false = box27686_26_gram2205_left := by decide +kernel

private def box27686_26_gram2205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2205_run0 0 0 1 10 (152183712950925) true).map Grid.toRows)
private def box27686_26_gram2205_right : Option (Grid 12) := box27686_26_gram2205_rightRows.map Grid.ofRows
private theorem box27686_26_gram2205_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2205_run0 0 0 1 10 (152183712950925) true = box27686_26_gram2205_right := by decide +kernel

private def box27686_26_gram2206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2205_left.bind (run row27686Orientation.signs 14 0x61a5a65376536352527332a0a273537132a043a787a175a154a1a031))).map Grid.toRows)
private def box27686_26_gram2206_run0 : Option (Grid 12) := box27686_26_gram2206_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2206_run0_eq : (box27686_26_gram2205_left.bind (run row27686Orientation.signs 14 0x61a5a65376536352527332a0a273537132a043a787a175a154a1a031)) = box27686_26_gram2206_run0 := by decide +kernel

private theorem box27686_26_gram2206_run : box27686_26_gram2205_left.bind (run row27686Orientation.signs 14 0x61a5a65376536352527332a0a273537132a043a787a175a154a1a031) = box27686_26_gram2206_run0 :=
  box27686_26_gram2206_run0_eq

private def box27686_26_gram2206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2206_run0 0 0 1 7 (-38946335238856) false).map Grid.toRows)
private def box27686_26_gram2206_left : Option (Grid 12) := box27686_26_gram2206_leftRows.map Grid.ofRows
private theorem box27686_26_gram2206_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2206_run0 0 0 1 7 (-38946335238856) false = box27686_26_gram2206_left := by decide +kernel

private def box27686_26_gram2206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2206_run0 0 0 1 7 (-38946335238856) true).map Grid.toRows)
private def box27686_26_gram2206_right : Option (Grid 12) := box27686_26_gram2206_rightRows.map Grid.ofRows
private theorem box27686_26_gram2206_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2206_run0 0 0 1 7 (-38946335238856) true = box27686_26_gram2206_right := by decide +kernel

private def box27686_26_gram2207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2206_left.bind (run row27686Orientation.signs 18 0x32a061759574a273a07370519731762132a02173a07350739143a07275a1a37143717031))).map Grid.toRows)
private def box27686_26_gram2207_run0 : Option (Grid 12) := box27686_26_gram2207_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2207_run0_eq : (box27686_26_gram2206_left.bind (run row27686Orientation.signs 18 0x32a061759574a273a07370519731762132a02173a07350739143a07275a1a37143717031)) = box27686_26_gram2207_run0 := by decide +kernel

private theorem box27686_26_gram2207_run : box27686_26_gram2206_left.bind (run row27686Orientation.signs 18 0x32a061759574a273a07370519731762132a02173a07350739143a07275a1a37143717031) = box27686_26_gram2207_run0 :=
  box27686_26_gram2207_run0_eq

private def box27686_26_gram2207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2207_run0 0 0 3 7 (61378247929926) false).map Grid.toRows)
private def box27686_26_gram2207_left : Option (Grid 12) := box27686_26_gram2207_leftRows.map Grid.ofRows
private theorem box27686_26_gram2207_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2207_run0 0 0 3 7 (61378247929926) false = box27686_26_gram2207_left := by decide +kernel

private def box27686_26_gram2207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2207_run0 0 0 3 7 (61378247929926) true).map Grid.toRows)
private def box27686_26_gram2207_right : Option (Grid 12) := box27686_26_gram2207_rightRows.map Grid.ofRows
private theorem box27686_26_gram2207_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2207_run0 0 0 3 7 (61378247929926) true = box27686_26_gram2207_right := by decide +kernel

private def box27686_26_gram2208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2207_left.bind (run row27686Orientation.signs 32 0x61a587a3a27382732173a3727051a62132a0a94087a390a3a2732173a0735073a37232a0a940a27370515031403132a0a273a0739143a072a371537143717031))).map Grid.toRows)
private def box27686_26_gram2208_run0 : Option (Grid 12) := box27686_26_gram2208_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2208_run0_eq : (box27686_26_gram2207_left.bind (run row27686Orientation.signs 32 0x61a587a3a27382732173a3727051a62132a0a94087a390a3a2732173a0735073a37232a0a940a27370515031403132a0a273a0739143a072a371537143717031)) = box27686_26_gram2208_run0 := by decide +kernel

private theorem box27686_26_gram2208_run : box27686_26_gram2207_left.bind (run row27686Orientation.signs 32 0x61a587a3a27382732173a3727051a62132a0a94087a390a3a2732173a0735073a37232a0a940a27370515031403132a0a273a0739143a072a371537143717031) = box27686_26_gram2208_run0 :=
  box27686_26_gram2208_run0_eq

private def box27686_26_gram2208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2208_run0 0 0 1 10 (146524557457807) false).map Grid.toRows)
private def box27686_26_gram2208_left : Option (Grid 12) := box27686_26_gram2208_leftRows.map Grid.ofRows
private theorem box27686_26_gram2208_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2208_run0 0 0 1 10 (146524557457807) false = box27686_26_gram2208_left := by decide +kernel

private def box27686_26_gram2208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2208_run0 0 0 1 10 (146524557457807) true).map Grid.toRows)
private def box27686_26_gram2208_right : Option (Grid 12) := box27686_26_gram2208_rightRows.map Grid.ofRows
private theorem box27686_26_gram2208_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2208_run0 0 0 1 10 (146524557457807) true = box27686_26_gram2208_right := by decide +kernel

private def box27686_26_gram2209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2208_left.bind (run row27686Orientation.signs 26 0xb162862121a761a58573a27382738173217387a182a1a62132a021a787a32173a372a0517051503132a08173a0735371705175a1))).map Grid.toRows)
private def box27686_26_gram2209_run0 : Option (Grid 12) := box27686_26_gram2209_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2209_run0_eq : (box27686_26_gram2208_left.bind (run row27686Orientation.signs 26 0xb162862121a761a58573a27382738173217387a182a1a62132a021a787a32173a372a0517051503132a08173a0735371705175a1)) = box27686_26_gram2209_run0 := by decide +kernel

private theorem box27686_26_gram2209_run : box27686_26_gram2208_left.bind (run row27686Orientation.signs 26 0xb162862121a761a58573a27382738173217387a182a1a62132a021a787a32173a372a0517051503132a08173a0735371705175a1) = box27686_26_gram2209_run0 :=
  box27686_26_gram2209_run0_eq

private def box27686_26_gram2209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2209_run0 0 0 1 7 (-44578356807120) false).map Grid.toRows)
private def box27686_26_gram2209_left : Option (Grid 12) := box27686_26_gram2209_leftRows.map Grid.ofRows
private theorem box27686_26_gram2209_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2209_run0 0 0 1 7 (-44578356807120) false = box27686_26_gram2209_left := by decide +kernel

private def box27686_26_gram2209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2209_run0 0 0 1 7 (-44578356807120) true).map Grid.toRows)
private def box27686_26_gram2209_right : Option (Grid 12) := box27686_26_gram2209_rightRows.map Grid.ofRows
private theorem box27686_26_gram2209_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2209_run0 0 0 1 7 (-44578356807120) true = box27686_26_gram2209_right := by decide +kernel

private def box27686_26_gram2210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2209_left.bind (run row27686Orientation.signs 29 0x81b6b1766175b193b7818621762182a0b39881a798b69675b79487a380a3b1932173a07398539753954391435471a37153714371705197317621))).map Grid.toRows)
private def box27686_26_gram2210_run0 : Option (Grid 12) := box27686_26_gram2210_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2210_run0_eq : (box27686_26_gram2209_left.bind (run row27686Orientation.signs 29 0x81b6b1766175b193b7818621762182a0b39881a798b69675b79487a380a3b1932173a07398539753954391435471a37153714371705197317621)) = box27686_26_gram2210_run0 := by decide +kernel

private theorem box27686_26_gram2210_run : box27686_26_gram2209_left.bind (run row27686Orientation.signs 29 0x81b6b1766175b193b7818621762182a0b39881a798b69675b79487a380a3b1932173a07398539753954391435471a37153714371705197317621) = box27686_26_gram2210_run0 :=
  box27686_26_gram2210_run0_eq

def box27686_26_gram2210 : Tree 12 := .close 29 0x81b6b1766175b193b7818621762182a0b39881a798b69675b79487a380a3b1932173a07398539753954391435471a37153714371705197317621
private theorem box27686_26_gram2210_checked : box27686_26_gram2210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2209_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2210_run (by decide +kernel)

private def box27686_26_gram2211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2209_right.bind (run row27686Orientation.signs 32 0x81b6b17661a5b78586756175b79487a385a3b1938573a37285715371a621762132a086b9b39832a721a798b69675617587a3a273a0739853975395439143a07287a175a154a1a4715471a3715371437170317621))).map Grid.toRows)
private def box27686_26_gram2211_run0 : Option (Grid 12) := box27686_26_gram2211_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2211_run0_eq : (box27686_26_gram2209_right.bind (run row27686Orientation.signs 32 0x81b6b17661a5b78586756175b79487a385a3b1938573a37285715371a621762132a086b9b39832a721a798b69675617587a3a273a0739853975395439143a07287a175a154a1a4715471a3715371437170317621)) = box27686_26_gram2211_run0 := by decide +kernel

private def box27686_26_gram2211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2211_run0.bind (run row27686Orientation.signs 10 0x81b6b17661a5b78586756175b79487a385a3b193))).map Grid.toRows)
private def box27686_26_gram2211_run32 : Option (Grid 12) := box27686_26_gram2211_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2211_run32_eq : (box27686_26_gram2211_run0.bind (run row27686Orientation.signs 10 0x81b6b17661a5b78586756175b79487a385a3b193)) = box27686_26_gram2211_run32 := by decide +kernel

private theorem box27686_26_gram2211_run : box27686_26_gram2209_right.bind (run row27686Orientation.signs 42 0x81b6b17661a5b78586756175b79487a385a3b1938573a37285715371a621762132a086b9b39832a721a798b69675617587a3a273a0739853975395439143a07287a175a154a1a4715471a3715371437170317621) = box27686_26_gram2211_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x81b6b17661a5b78586756175b79487a385a3b1938573a37285715371a621762132a086b9b39832a721a798b69675617587a3a273a0739853975395439143a07287a175a154a1a4715471a3715371437170317621 box27686_26_gram2211_run0_eq (box27686_26_gram2211_run32_eq)

def box27686_26_gram2211 : Tree 12 := .close 42 0x81b6b17661a5b78586756175b79487a385a3b1938573a37285715371a621762132a086b9b39832a721a798b69675617587a3a273a0739853975395439143a07287a175a154a1a4715471a3715371437170317621
private theorem box27686_26_gram2211_checked : box27686_26_gram2211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2209_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2211_run (by decide +kernel)

def box27686_26_gram2209 : Tree 12 := .split 26 0xb162862121a761a58573a27382738173217387a182a1a62132a021a787a32173a372a0517051503132a08173a0735371705175a1 1 7 (-44578356807120) box27686_26_gram2210 box27686_26_gram2211
private theorem box27686_26_gram2209_checked : box27686_26_gram2209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2208_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2209_run box27686_26_gram2209_left_eq box27686_26_gram2209_right_eq box27686_26_gram2210_checked box27686_26_gram2211_checked

private def box27686_26_gram2212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2208_right.bind (run row27686Orientation.signs 32 0x96b898b696a3a37286716371a6217621632132a0a940984086b984a781a721a798b661a587a390a380a3a2732173a07398a2a37287a182a1967170514031a6218621762192a032a0a940974043a732a721a761a590a3a2738173a07350739753954387a175a154a182a180a1a471a371a621))).map Grid.toRows)
private def box27686_26_gram2212_run0 : Option (Grid 12) := box27686_26_gram2212_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2212_run0_eq : (box27686_26_gram2208_right.bind (run row27686Orientation.signs 32 0x96b898b696a3a37286716371a6217621632132a0a940984086b984a781a721a798b661a587a390a380a3a2732173a07398a2a37287a182a1967170514031a6218621762192a032a0a940974043a732a721a761a590a3a2738173a07350739753954387a175a154a182a180a1a471a371a621)) = box27686_26_gram2212_run0 := by decide +kernel

private def box27686_26_gram2212_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2212_run0.bind (run row27686Orientation.signs 25 0x96b898b696a3a37286716371a6217621632132a0a940984086b984a781a721a798b661a587a390a380a3a2732173a07398a2))).map Grid.toRows)
private def box27686_26_gram2212_run32 : Option (Grid 12) := box27686_26_gram2212_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2212_run32_eq : (box27686_26_gram2212_run0.bind (run row27686Orientation.signs 25 0x96b898b696a3a37286716371a6217621632132a0a940984086b984a781a721a798b661a587a390a380a3a2732173a07398a2)) = box27686_26_gram2212_run32 := by decide +kernel

private theorem box27686_26_gram2212_run : box27686_26_gram2208_right.bind (run row27686Orientation.signs 57 0x96b898b696a3a37286716371a6217621632132a0a940984086b984a781a721a798b661a587a390a380a3a2732173a07398a2a37287a182a1967170514031a6218621762192a032a0a940974043a732a721a761a590a3a2738173a07350739753954387a175a154a182a180a1a471a371a621) = box27686_26_gram2212_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x96b898b696a3a37286716371a6217621632132a0a940984086b984a781a721a798b661a587a390a380a3a2732173a07398a2a37287a182a1967170514031a6218621762192a032a0a940974043a732a721a761a590a3a2738173a07350739753954387a175a154a182a180a1a471a371a621 box27686_26_gram2212_run0_eq (box27686_26_gram2212_run32_eq)

def box27686_26_gram2212 : Tree 12 := .close 57 0x96b898b696a3a37286716371a6217621632132a0a940984086b984a781a721a798b661a587a390a380a3a2732173a07398a2a37287a182a1967170514031a6218621762192a032a0a940974043a732a721a761a590a3a2738173a07350739753954387a175a154a182a180a1a471a371a621
private theorem box27686_26_gram2212_checked : box27686_26_gram2212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2208_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2212_run (by decide +kernel)

def box27686_26_gram2208 : Tree 12 := .split 32 0x61a587a3a27382732173a3727051a62132a0a94087a390a3a2732173a0735073a37232a0a940a27370515031403132a0a273a0739143a072a371537143717031 1 10 (146524557457807) box27686_26_gram2209 box27686_26_gram2212
private theorem box27686_26_gram2208_checked : box27686_26_gram2208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2207_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2208_run box27686_26_gram2208_left_eq box27686_26_gram2208_right_eq box27686_26_gram2209_checked box27686_26_gram2212_checked

private def box27686_26_gram2213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2207_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671862176216321984086b984a721a798b661a587a382a390a3a2738273817321738073a37287a19671a6218621762182a032a0a940984084a721a7617587a380a3a27381732173a073a37282a180a17051973150314031762132a032a721a787a3a2732173a073975395439143a372a072a371537143717031))).map Grid.toRows)
private def box27686_26_gram2213_run0 : Option (Grid 12) := box27686_26_gram2213_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2213_run0_eq : (box27686_26_gram2207_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671862176216321984086b984a721a798b661a587a382a390a3a2738273817321738073a37287a19671a6218621762182a032a0a940984084a721a7617587a380a3a27381732173a073a37282a180a17051973150314031762132a032a721a787a3a2732173a073975395439143a372a072a371537143717031)) = box27686_26_gram2213_run0 := by decide +kernel

private def box27686_26_gram2213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2213_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671862176216321984086b984a721a798b661a587a382a390a3a2738273817321738073a37287a19671a6218621762182a032a0a940984084a7))).map Grid.toRows)
private def box27686_26_gram2213_run32 : Option (Grid 12) := box27686_26_gram2213_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2213_run32_eq : (box27686_26_gram2213_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671862176216321984086b984a721a798b661a587a382a390a3a2738273817321738073a37287a19671a6218621762182a032a0a940984084a7)) = box27686_26_gram2213_run32 := by decide +kernel

private def box27686_26_gram2213_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2213_run32.bind (run row27686Orientation.signs 1 0x63b9))).map Grid.toRows)
private def box27686_26_gram2213_run64 : Option (Grid 12) := box27686_26_gram2213_run64Rows.map Grid.ofRows
private theorem box27686_26_gram2213_run64_eq : (box27686_26_gram2213_run32.bind (run row27686Orientation.signs 1 0x63b9)) = box27686_26_gram2213_run64 := by decide +kernel

private theorem box27686_26_gram2213_run : box27686_26_gram2207_right.bind (run row27686Orientation.signs 65 0x63b996b8b39898b69671862176216321984086b984a721a798b661a587a382a390a3a2738273817321738073a37287a19671a6218621762182a032a0a940984084a721a7617587a380a3a27381732173a073a37282a180a17051973150314031762132a032a721a787a3a2732173a073975395439143a372a072a371537143717031) = box27686_26_gram2213_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x63b996b8b39898b69671862176216321984086b984a721a798b661a587a382a390a3a2738273817321738073a37287a19671a6218621762182a032a0a940984084a721a7617587a380a3a27381732173a073a37282a180a17051973150314031762132a032a721a787a3a2732173a073975395439143a372a072a371537143717031 box27686_26_gram2213_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x63b996b8b39898b69671862176216321984086b984a721a798b661a587a382a390a3a2738273817321738073a37287a19671a6218621762182a032a0a940984084a7 box27686_26_gram2213_run32_eq (box27686_26_gram2213_run64_eq))

def box27686_26_gram2213 : Tree 12 := .close 65 0x63b996b8b39898b69671862176216321984086b984a721a798b661a587a382a390a3a2738273817321738073a37287a19671a6218621762182a032a0a940984084a721a7617587a380a3a27381732173a073a37282a180a17051973150314031762132a032a721a787a3a2732173a073975395439143a372a072a371537143717031
private theorem box27686_26_gram2213_checked : box27686_26_gram2213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2207_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2213_run (by decide +kernel)

def box27686_26_gram2207 : Tree 12 := .split 18 0x32a061759574a273a07370519731762132a02173a07350739143a07275a1a37143717031 3 7 (61378247929926) box27686_26_gram2208 box27686_26_gram2213
private theorem box27686_26_gram2207_checked : box27686_26_gram2207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2206_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2207_run box27686_26_gram2207_left_eq box27686_26_gram2207_right_eq box27686_26_gram2208_checked box27686_26_gram2213_checked

private def box27686_26_gram2214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2206_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b698a28621632192a032a0a940964081a721a76475617587a382a390a3a27382732173a37287a182a1647140317621602132a0a94043a781a721a7617587a390a3a2732173a3726451a0515031762132a0a94021a76175a273217350735341a0314031762132a0213021a7a07275a1a4715471a37143717031))).map Grid.toRows)
private def box27686_26_gram2214_run0 : Option (Grid 12) := box27686_26_gram2214_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2214_run0_eq : (box27686_26_gram2206_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b698a28621632192a032a0a940964081a721a76475617587a382a390a3a27382732173a37287a182a1647140317621602132a0a94043a781a721a7617587a390a3a2732173a3726451a0515031762132a0a94021a76175a273217350735341a0314031762132a0213021a7a07275a1a4715471a37143717031)) = box27686_26_gram2214_run0 := by decide +kernel

private def box27686_26_gram2214_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2214_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b698a28621632192a032a0a940964081a721a76475617587a382a390a3a27382732173a37287a182a1647140317621602132a0a94043a781a7))).map Grid.toRows)
private def box27686_26_gram2214_run32 : Option (Grid 12) := box27686_26_gram2214_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2214_run32_eq : (box27686_26_gram2214_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b698a28621632192a032a0a940964081a721a76475617587a382a390a3a27382732173a37287a182a1647140317621602132a0a94043a781a7)) = box27686_26_gram2214_run32 := by decide +kernel

private theorem box27686_26_gram2214_run : box27686_26_gram2206_right.bind (run row27686Orientation.signs 64 0x63b996b8b39898b698a28621632192a032a0a940964081a721a76475617587a382a390a3a27382732173a37287a182a1647140317621602132a0a94043a781a721a7617587a390a3a2732173a3726451a0515031762132a0a94021a76175a273217350735341a0314031762132a0213021a7a07275a1a4715471a37143717031) = box27686_26_gram2214_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x63b996b8b39898b698a28621632192a032a0a940964081a721a76475617587a382a390a3a27382732173a37287a182a1647140317621602132a0a94043a781a721a7617587a390a3a2732173a3726451a0515031762132a0a94021a76175a273217350735341a0314031762132a0213021a7a07275a1a4715471a37143717031 box27686_26_gram2214_run0_eq (box27686_26_gram2214_run32_eq)

def box27686_26_gram2214 : Tree 12 := .close 64 0x63b996b8b39898b698a28621632192a032a0a940964081a721a76475617587a382a390a3a27382732173a37287a182a1647140317621602132a0a94043a781a721a7617587a390a3a2732173a3726451a0515031762132a0a94021a76175a273217350735341a0314031762132a0213021a7a07275a1a4715471a37143717031
private theorem box27686_26_gram2214_checked : box27686_26_gram2214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2206_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2214_run (by decide +kernel)

def box27686_26_gram2206 : Tree 12 := .split 14 0x61a5a65376536352527332a0a273537132a043a787a175a154a1a031 1 7 (-38946335238856) box27686_26_gram2207 box27686_26_gram2214
private theorem box27686_26_gram2206_checked : box27686_26_gram2206.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2205_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2206_run box27686_26_gram2206_left_eq box27686_26_gram2206_right_eq box27686_26_gram2207_checked box27686_26_gram2214_checked

private def box27686_26_gram2215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2205_right.bind (run row27686Orientation.signs 6 0x32a0a273a03132a0a371a031))).map Grid.toRows)
private def box27686_26_gram2215_run0 : Option (Grid 12) := box27686_26_gram2215_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2215_run0_eq : (box27686_26_gram2205_right.bind (run row27686Orientation.signs 6 0x32a0a273a03132a0a371a031)) = box27686_26_gram2215_run0 := by decide +kernel

private theorem box27686_26_gram2215_run : box27686_26_gram2205_right.bind (run row27686Orientation.signs 6 0x32a0a273a03132a0a371a031) = box27686_26_gram2215_run0 :=
  box27686_26_gram2215_run0_eq

private def box27686_26_gram2215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2215_run0 0 0 1 7 (-38946335238856) false).map Grid.toRows)
private def box27686_26_gram2215_left : Option (Grid 12) := box27686_26_gram2215_leftRows.map Grid.ofRows
private theorem box27686_26_gram2215_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2215_run0 0 0 1 7 (-38946335238856) false = box27686_26_gram2215_left := by decide +kernel

private def box27686_26_gram2215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2215_run0 0 0 1 7 (-38946335238856) true).map Grid.toRows)
private def box27686_26_gram2215_right : Option (Grid 12) := box27686_26_gram2215_rightRows.map Grid.ofRows
private theorem box27686_26_gram2215_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2215_run0 0 0 1 7 (-38946335238856) true = box27686_26_gram2215_right := by decide +kernel

private def box27686_26_gram2216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2215_left.bind (run row27686Orientation.signs 9 0x312032a7a32132a0213032a721a7a273a371))).map Grid.toRows)
private def box27686_26_gram2216_run0 : Option (Grid 12) := box27686_26_gram2216_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2216_run0_eq : (box27686_26_gram2215_left.bind (run row27686Orientation.signs 9 0x312032a7a32132a0213032a721a7a273a371)) = box27686_26_gram2216_run0 := by decide +kernel

private theorem box27686_26_gram2216_run : box27686_26_gram2215_left.bind (run row27686Orientation.signs 9 0x312032a7a32132a0213032a721a7a273a371) = box27686_26_gram2216_run0 :=
  box27686_26_gram2216_run0_eq

def box27686_26_gram2216 : Tree 12 := .close 9 0x312032a7a32132a0213032a721a7a273a371
private theorem box27686_26_gram2216_checked : box27686_26_gram2216.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2215_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2216_run (by decide +kernel)

private def box27686_26_gram2217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2215_right.bind (run row27686Orientation.signs 6 0x321032a721a721a3a273a371))).map Grid.toRows)
private def box27686_26_gram2217_run0 : Option (Grid 12) := box27686_26_gram2217_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2217_run0_eq : (box27686_26_gram2215_right.bind (run row27686Orientation.signs 6 0x321032a721a721a3a273a371)) = box27686_26_gram2217_run0 := by decide +kernel

private theorem box27686_26_gram2217_run : box27686_26_gram2215_right.bind (run row27686Orientation.signs 6 0x321032a721a721a3a273a371) = box27686_26_gram2217_run0 :=
  box27686_26_gram2217_run0_eq

def box27686_26_gram2217 : Tree 12 := .close 6 0x321032a721a721a3a273a371
private theorem box27686_26_gram2217_checked : box27686_26_gram2217.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2215_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2217_run (by decide +kernel)

def box27686_26_gram2215 : Tree 12 := .split 6 0x32a0a273a03132a0a371a031 1 7 (-38946335238856) box27686_26_gram2216 box27686_26_gram2217
private theorem box27686_26_gram2215_checked : box27686_26_gram2215.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2205_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2215_run box27686_26_gram2215_left_eq box27686_26_gram2215_right_eq box27686_26_gram2216_checked box27686_26_gram2217_checked

def box27686_26_gram2205 : Tree 12 := .split 8 0x637232a0a27376536372a072a3717031 1 10 (152183712950925) box27686_26_gram2206 box27686_26_gram2215
theorem box27686_26_gram2205_checked : box27686_26_gram2205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2189_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2205_run box27686_26_gram2205_left_eq box27686_26_gram2205_right_eq box27686_26_gram2206_checked box27686_26_gram2215_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
