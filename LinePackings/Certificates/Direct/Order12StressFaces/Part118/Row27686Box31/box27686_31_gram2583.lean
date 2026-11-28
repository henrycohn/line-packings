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
private def box27686_31_gram2583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2567_right.bind (run row27686Orientation.signs 9 0x87a1403187a39753a34143a775a1a471a341))).map Grid.toRows)
private def box27686_31_gram2583_run0 : Option (Grid 12) := box27686_31_gram2583_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2583_run0_eq : (box27686_31_gram2567_right.bind (run row27686Orientation.signs 9 0x87a1403187a39753a34143a775a1a471a341)) = box27686_31_gram2583_run0 := by decide +kernel

private theorem box27686_31_gram2583_run : box27686_31_gram2567_right.bind (run row27686Orientation.signs 9 0x87a1403187a39753a34143a775a1a471a341) = box27686_31_gram2583_run0 :=
  box27686_31_gram2583_run0_eq

private def box27686_31_gram2583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2583_run0 0 0 1 7 (-84797596348971) false).map Grid.toRows)
private def box27686_31_gram2583_left : Option (Grid 12) := box27686_31_gram2583_leftRows.map Grid.ofRows
private theorem box27686_31_gram2583_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2583_run0 0 0 1 7 (-84797596348971) false = box27686_31_gram2583_left := by decide +kernel

private def box27686_31_gram2583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2583_run0 0 0 1 7 (-84797596348971) true).map Grid.toRows)
private def box27686_31_gram2583_right : Option (Grid 12) := box27686_31_gram2583_rightRows.map Grid.ofRows
private theorem box27686_31_gram2583_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2583_run0 0 0 1 7 (-84797596348971) true = box27686_31_gram2583_right := by decide +kernel

private def box27686_31_gram2584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2583_left.bind (run row27686Orientation.signs 22 0xa273a34132a043a7a273a051a341503143a75371a3413270984084a743a7a6758073507375a1a47163717031))).map Grid.toRows)
private def box27686_31_gram2584_run0 : Option (Grid 12) := box27686_31_gram2584_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2584_run0_eq : (box27686_31_gram2583_left.bind (run row27686Orientation.signs 22 0xa273a34132a043a7a273a051a341503143a75371a3413270984084a743a7a6758073507375a1a47163717031)) = box27686_31_gram2584_run0 := by decide +kernel

private theorem box27686_31_gram2584_run : box27686_31_gram2583_left.bind (run row27686Orientation.signs 22 0xa273a34132a043a7a273a051a341503143a75371a3413270984084a743a7a6758073507375a1a47163717031) = box27686_31_gram2584_run0 :=
  box27686_31_gram2584_run0_eq

private def box27686_31_gram2584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2584_run0 0 0 3 7 (51527598439919) false).map Grid.toRows)
private def box27686_31_gram2584_left : Option (Grid 12) := box27686_31_gram2584_leftRows.map Grid.ofRows
private theorem box27686_31_gram2584_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2584_run0 0 0 3 7 (51527598439919) false = box27686_31_gram2584_left := by decide +kernel

private def box27686_31_gram2584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2584_run0 0 0 3 7 (51527598439919) true).map Grid.toRows)
private def box27686_31_gram2584_right : Option (Grid 12) := box27686_31_gram2584_rightRows.map Grid.ofRows
private theorem box27686_31_gram2584_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2584_run0 0 0 3 7 (51527598439919) true = box27686_31_gram2584_right := by decide +kernel

private def box27686_31_gram2585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2584_left.bind (run row27686Orientation.signs 16 0x769292a392a0403132a0a940974043a7a07390436372a3414031327043a77031))).map Grid.toRows)
private def box27686_31_gram2585_run0 : Option (Grid 12) := box27686_31_gram2585_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2585_run0_eq : (box27686_31_gram2584_left.bind (run row27686Orientation.signs 16 0x769292a392a0403132a0a940974043a7a07390436372a3414031327043a77031)) = box27686_31_gram2585_run0 := by decide +kernel

private theorem box27686_31_gram2585_run : box27686_31_gram2584_left.bind (run row27686Orientation.signs 16 0x769292a392a0403132a0a940974043a7a07390436372a3414031327043a77031) = box27686_31_gram2585_run0 :=
  box27686_31_gram2585_run0_eq

private def box27686_31_gram2585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2585_run0 0 0 1 10 (159278395721530) false).map Grid.toRows)
private def box27686_31_gram2585_left : Option (Grid 12) := box27686_31_gram2585_leftRows.map Grid.ofRows
private theorem box27686_31_gram2585_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2585_run0 0 0 1 10 (159278395721530) false = box27686_31_gram2585_left := by decide +kernel

private def box27686_31_gram2585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2585_run0 0 0 1 10 (159278395721530) true).map Grid.toRows)
private def box27686_31_gram2585_right : Option (Grid 12) := box27686_31_gram2585_rightRows.map Grid.ofRows
private theorem box27686_31_gram2585_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2585_run0 0 0 1 10 (159278395721530) true = box27686_31_gram2585_right := by decide +kernel

private def box27686_31_gram2586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2585_left.bind (run row27686Orientation.signs 32 0x96b898b6967186217621974086b961a5967590a38193987382732173a621762132a061a587a396a39573a2732173a65391437692967263525371a34192a032a0a940974092a390a3a2735273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_31_gram2586_run0 : Option (Grid 12) := box27686_31_gram2586_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2586_run0_eq : (box27686_31_gram2585_left.bind (run row27686Orientation.signs 32 0x96b898b6967186217621974086b961a5967590a38193987382732173a621762132a061a587a396a39573a2732173a65391437692967263525371a34192a032a0a940974092a390a3a2735273a07375a1a471a051a341)) = box27686_31_gram2586_run0 := by decide +kernel

private def box27686_31_gram2586_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2586_run0.bind (run row27686Orientation.signs 11 0x96b898b6967186217621974086b961a5967590a38193))).map Grid.toRows)
private def box27686_31_gram2586_run32 : Option (Grid 12) := box27686_31_gram2586_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2586_run32_eq : (box27686_31_gram2586_run0.bind (run row27686Orientation.signs 11 0x96b898b6967186217621974086b961a5967590a38193)) = box27686_31_gram2586_run32 := by decide +kernel

private theorem box27686_31_gram2586_run : box27686_31_gram2585_left.bind (run row27686Orientation.signs 43 0x96b898b6967186217621974086b961a5967590a38193987382732173a621762132a061a587a396a39573a2732173a65391437692967263525371a34192a032a0a940974092a390a3a2735273a07375a1a471a051a341) = box27686_31_gram2586_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x96b898b6967186217621974086b961a5967590a38193987382732173a621762132a061a587a396a39573a2732173a65391437692967263525371a34192a032a0a940974092a390a3a2735273a07375a1a471a051a341 box27686_31_gram2586_run0_eq (box27686_31_gram2586_run32_eq)

def box27686_31_gram2586 : Tree 12 := .close 43 0x96b898b6967186217621974086b961a5967590a38193987382732173a621762132a061a587a396a39573a2732173a65391437692967263525371a34192a032a0a940974092a390a3a2735273a07375a1a471a051a341
private theorem box27686_31_gram2586_checked : box27686_31_gram2586.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2585_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2586_run (by decide +kernel)

private def box27686_31_gram2587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2585_right.bind (run row27686Orientation.signs 32 0x76327691639196719761762132a063a996b898b661a5967597a39571a341a6218621762186b961a597a396a39873a27382732173a653914363527632537132a0a940974043a7a67587a381a390a3a2735273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_31_gram2587_run0 : Option (Grid 12) := box27686_31_gram2587_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2587_run0_eq : (box27686_31_gram2585_right.bind (run row27686Orientation.signs 32 0x76327691639196719761762132a063a996b898b661a5967597a39571a341a6218621762186b961a597a396a39873a27382732173a653914363527632537132a0a940974043a7a67587a381a390a3a2735273a07375a1a471a051a341)) = box27686_31_gram2587_run0 := by decide +kernel

private def box27686_31_gram2587_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2587_run0.bind (run row27686Orientation.signs 14 0x76327691639196719761762132a063a996b898b661a5967597a39571))).map Grid.toRows)
private def box27686_31_gram2587_run32 : Option (Grid 12) := box27686_31_gram2587_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2587_run32_eq : (box27686_31_gram2587_run0.bind (run row27686Orientation.signs 14 0x76327691639196719761762132a063a996b898b661a5967597a39571)) = box27686_31_gram2587_run32 := by decide +kernel

private theorem box27686_31_gram2587_run : box27686_31_gram2585_right.bind (run row27686Orientation.signs 46 0x76327691639196719761762132a063a996b898b661a5967597a39571a341a6218621762186b961a597a396a39873a27382732173a653914363527632537132a0a940974043a7a67587a381a390a3a2735273a07375a1a471a051a341) = box27686_31_gram2587_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x76327691639196719761762132a063a996b898b661a5967597a39571a341a6218621762186b961a597a396a39873a27382732173a653914363527632537132a0a940974043a7a67587a381a390a3a2735273a07375a1a471a051a341 box27686_31_gram2587_run0_eq (box27686_31_gram2587_run32_eq)

def box27686_31_gram2587 : Tree 12 := .close 46 0x76327691639196719761762132a063a996b898b661a5967597a39571a341a6218621762186b961a597a396a39873a27382732173a653914363527632537132a0a940974043a7a67587a381a390a3a2735273a07375a1a471a051a341
private theorem box27686_31_gram2587_checked : box27686_31_gram2587.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2585_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2587_run (by decide +kernel)

def box27686_31_gram2585 : Tree 12 := .split 16 0x769292a392a0403132a0a940974043a7a07390436372a3414031327043a77031 1 10 (159278395721530) box27686_31_gram2586 box27686_31_gram2587
private theorem box27686_31_gram2585_checked : box27686_31_gram2585.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2584_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2585_run box27686_31_gram2585_left_eq box27686_31_gram2585_right_eq box27686_31_gram2586_checked box27686_31_gram2587_checked

private def box27686_31_gram2588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2584_right.bind (run row27686Orientation.signs 32 0x976276919761926196b898b661a592a39873a2739671a6218621762132a0a940974086b961a581939873a27382732173914390439671a3414031a621762132a0974043a761a587a3a273a62132a061a5a2732173a653765391439043635232a0a2735273a0736372a341403132a043a7a273a073637153713271703132a0))).map Grid.toRows)
private def box27686_31_gram2588_run0 : Option (Grid 12) := box27686_31_gram2588_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2588_run0_eq : (box27686_31_gram2584_right.bind (run row27686Orientation.signs 32 0x976276919761926196b898b661a592a39873a2739671a6218621762132a0a940974086b961a581939873a27382732173914390439671a3414031a621762132a0974043a761a587a3a273a62132a061a5a2732173a653765391439043635232a0a2735273a0736372a341403132a043a7a273a073637153713271703132a0)) = box27686_31_gram2588_run0 := by decide +kernel

private def box27686_31_gram2588_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2588_run0.bind (run row27686Orientation.signs 31 0x976276919761926196b898b661a592a39873a2739671a6218621762132a0a940974086b961a581939873a27382732173914390439671a3414031a6217621))).map Grid.toRows)
private def box27686_31_gram2588_run32 : Option (Grid 12) := box27686_31_gram2588_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2588_run32_eq : (box27686_31_gram2588_run0.bind (run row27686Orientation.signs 31 0x976276919761926196b898b661a592a39873a2739671a6218621762132a0a940974086b961a581939873a27382732173914390439671a3414031a6217621)) = box27686_31_gram2588_run32 := by decide +kernel

private theorem box27686_31_gram2588_run : box27686_31_gram2584_right.bind (run row27686Orientation.signs 63 0x976276919761926196b898b661a592a39873a2739671a6218621762132a0a940974086b961a581939873a27382732173914390439671a3414031a621762132a0974043a761a587a3a273a62132a061a5a2732173a653765391439043635232a0a2735273a0736372a341403132a043a7a273a073637153713271703132a0) = box27686_31_gram2588_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x976276919761926196b898b661a592a39873a2739671a6218621762132a0a940974086b961a581939873a27382732173914390439671a3414031a621762132a0974043a761a587a3a273a62132a061a5a2732173a653765391439043635232a0a2735273a0736372a341403132a043a7a273a073637153713271703132a0 box27686_31_gram2588_run0_eq (box27686_31_gram2588_run32_eq)

def box27686_31_gram2588 : Tree 12 := .close 63 0x976276919761926196b898b661a592a39873a2739671a6218621762132a0a940974086b961a581939873a27382732173914390439671a3414031a621762132a0974043a761a587a3a273a62132a061a5a2732173a653765391439043635232a0a2735273a0736372a341403132a043a7a273a073637153713271703132a0
private theorem box27686_31_gram2588_checked : box27686_31_gram2588.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2584_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2588_run (by decide +kernel)

def box27686_31_gram2584 : Tree 12 := .split 22 0xa273a34132a043a7a273a051a341503143a75371a3413270984084a743a7a6758073507375a1a47163717031 3 7 (51527598439919) box27686_31_gram2585 box27686_31_gram2588
private theorem box27686_31_gram2584_checked : box27686_31_gram2584.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2583_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2584_run box27686_31_gram2584_left_eq box27686_31_gram2584_right_eq box27686_31_gram2585_checked box27686_31_gram2588_checked

private def box27686_31_gram2589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2583_right.bind (run row27686Orientation.signs 13 0xa341984043a78073a341403184a743a7a67575a1a471a3717031))).map Grid.toRows)
private def box27686_31_gram2589_run0 : Option (Grid 12) := box27686_31_gram2589_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2589_run0_eq : (box27686_31_gram2583_right.bind (run row27686Orientation.signs 13 0xa341984043a78073a341403184a743a7a67575a1a471a3717031)) = box27686_31_gram2589_run0 := by decide +kernel

private theorem box27686_31_gram2589_run : box27686_31_gram2583_right.bind (run row27686Orientation.signs 13 0xa341984043a78073a341403184a743a7a67575a1a471a3717031) = box27686_31_gram2589_run0 :=
  box27686_31_gram2589_run0_eq

private def box27686_31_gram2589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2589_run0 0 0 3 7 (51527598439919) false).map Grid.toRows)
private def box27686_31_gram2589_left : Option (Grid 12) := box27686_31_gram2589_leftRows.map Grid.ofRows
private theorem box27686_31_gram2589_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2589_run0 0 0 3 7 (51527598439919) false = box27686_31_gram2589_left := by decide +kernel

private def box27686_31_gram2589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2589_run0 0 0 3 7 (51527598439919) true).map Grid.toRows)
private def box27686_31_gram2589_right : Option (Grid 12) := box27686_31_gram2589_rightRows.map Grid.ofRows
private theorem box27686_31_gram2589_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2589_run0 0 0 3 7 (51527598439919) true = box27686_31_gram2589_right := by decide +kernel

private def box27686_31_gram2590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2589_left.bind (run row27686Orientation.signs 32 0x9761762196b898b661a598739671a62186217621974086b961a581939873a27382739143904396714031a621762132a0974043a761a587a3914390437692a3414031a62143a761a597a392a3a2732173a073a6536352a34132a03270a94043a75273a0736372537170313270))).map Grid.toRows)
private def box27686_31_gram2590_run0 : Option (Grid 12) := box27686_31_gram2590_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2590_run0_eq : (box27686_31_gram2589_left.bind (run row27686Orientation.signs 32 0x9761762196b898b661a598739671a62186217621974086b961a581939873a27382739143904396714031a621762132a0974043a761a587a3914390437692a3414031a62143a761a597a392a3a2732173a073a6536352a34132a03270a94043a75273a0736372537170313270)) = box27686_31_gram2590_run0 := by decide +kernel

private def box27686_31_gram2590_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2590_run0.bind (run row27686Orientation.signs 22 0x9761762196b898b661a598739671a62186217621974086b961a581939873a27382739143904396714031a621))).map Grid.toRows)
private def box27686_31_gram2590_run32 : Option (Grid 12) := box27686_31_gram2590_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2590_run32_eq : (box27686_31_gram2590_run0.bind (run row27686Orientation.signs 22 0x9761762196b898b661a598739671a62186217621974086b961a581939873a27382739143904396714031a621)) = box27686_31_gram2590_run32 := by decide +kernel

private theorem box27686_31_gram2590_run : box27686_31_gram2589_left.bind (run row27686Orientation.signs 54 0x9761762196b898b661a598739671a62186217621974086b961a581939873a27382739143904396714031a621762132a0974043a761a587a3914390437692a3414031a62143a761a597a392a3a2732173a073a6536352a34132a03270a94043a75273a0736372537170313270) = box27686_31_gram2590_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x9761762196b898b661a598739671a62186217621974086b961a581939873a27382739143904396714031a621762132a0974043a761a587a3914390437692a3414031a62143a761a597a392a3a2732173a073a6536352a34132a03270a94043a75273a0736372537170313270 box27686_31_gram2590_run0_eq (box27686_31_gram2590_run32_eq)

def box27686_31_gram2590 : Tree 12 := .close 54 0x9761762196b898b661a598739671a62186217621974086b961a581939873a27382739143904396714031a621762132a0974043a761a587a3914390437692a3414031a62143a761a597a392a3a2732173a073a6536352a34132a03270a94043a75273a0736372537170313270
private theorem box27686_31_gram2590_checked : box27686_31_gram2590.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2589_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2590_run (by decide +kernel)

private def box27686_31_gram2591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2589_right.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a581939873827391439671a6218621762186b961a587a396719741a341a6217621974043a761a581939873a27382739143a3414031a62132a0974043a761a597a387a3a2732173a073a653765390436352a341403132a03270a94043a75273a0736372537170313270))).map Grid.toRows)
private def box27686_31_gram2591_run0 : Option (Grid 12) := box27686_31_gram2591_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2591_run0_eq : (box27686_31_gram2589_right.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a581939873827391439671a6218621762186b961a587a396719741a341a6217621974043a761a581939873a27382739143a3414031a62132a0974043a761a597a387a3a2732173a073a653765390436352a341403132a03270a94043a75273a0736372537170313270)) = box27686_31_gram2591_run0 := by decide +kernel

private def box27686_31_gram2591_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2591_run0.bind (run row27686Orientation.signs 26 0x8691862186b996b898b661a581939873827391439671a6218621762186b961a587a396719741a341a6217621974043a761a58193))).map Grid.toRows)
private def box27686_31_gram2591_run32 : Option (Grid 12) := box27686_31_gram2591_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2591_run32_eq : (box27686_31_gram2591_run0.bind (run row27686Orientation.signs 26 0x8691862186b996b898b661a581939873827391439671a6218621762186b961a587a396719741a341a6217621974043a761a58193)) = box27686_31_gram2591_run32 := by decide +kernel

private theorem box27686_31_gram2591_run : box27686_31_gram2589_right.bind (run row27686Orientation.signs 58 0x8691862186b996b898b661a581939873827391439671a6218621762186b961a587a396719741a341a6217621974043a761a581939873a27382739143a3414031a62132a0974043a761a597a387a3a2732173a073a653765390436352a341403132a03270a94043a75273a0736372537170313270) = box27686_31_gram2591_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x8691862186b996b898b661a581939873827391439671a6218621762186b961a587a396719741a341a6217621974043a761a581939873a27382739143a3414031a62132a0974043a761a597a387a3a2732173a073a653765390436352a341403132a03270a94043a75273a0736372537170313270 box27686_31_gram2591_run0_eq (box27686_31_gram2591_run32_eq)

def box27686_31_gram2591 : Tree 12 := .close 58 0x8691862186b996b898b661a581939873827391439671a6218621762186b961a587a396719741a341a6217621974043a761a581939873a27382739143a3414031a62132a0974043a761a597a387a3a2732173a073a653765390436352a341403132a03270a94043a75273a0736372537170313270
private theorem box27686_31_gram2591_checked : box27686_31_gram2591.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2589_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2591_run (by decide +kernel)

def box27686_31_gram2589 : Tree 12 := .split 13 0xa341984043a78073a341403184a743a7a67575a1a471a3717031 3 7 (51527598439919) box27686_31_gram2590 box27686_31_gram2591
private theorem box27686_31_gram2589_checked : box27686_31_gram2589.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2583_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2589_run box27686_31_gram2589_left_eq box27686_31_gram2589_right_eq box27686_31_gram2590_checked box27686_31_gram2591_checked

def box27686_31_gram2583 : Tree 12 := .split 9 0x87a1403187a39753a34143a775a1a471a341 1 7 (-84797596348971) box27686_31_gram2584 box27686_31_gram2589
theorem box27686_31_gram2583_checked : box27686_31_gram2583.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2567_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2583_run box27686_31_gram2583_left_eq box27686_31_gram2583_right_eq box27686_31_gram2584_checked box27686_31_gram2589_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
