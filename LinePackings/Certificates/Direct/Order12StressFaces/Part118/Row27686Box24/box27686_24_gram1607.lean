module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram1607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1606_left.bind (run row27686Orientation.signs 2 0x92303270))).map Grid.toRows)
private def box27686_24_gram1607_run0 : Option (Grid 12) := box27686_24_gram1607_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1607_run0_eq : (box27686_24_gram1606_left.bind (run row27686Orientation.signs 2 0x92303270)) = box27686_24_gram1607_run0 := by decide +kernel

private theorem box27686_24_gram1607_run : box27686_24_gram1606_left.bind (run row27686Orientation.signs 2 0x92303270) = box27686_24_gram1607_run0 :=
  box27686_24_gram1607_run0_eq

private def box27686_24_gram1607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1607_run0 0 0 1 7 (-83406183512807) false).map Grid.toRows)
private def box27686_24_gram1607_left : Option (Grid 12) := box27686_24_gram1607_leftRows.map Grid.ofRows
private theorem box27686_24_gram1607_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1607_run0 0 0 1 7 (-83406183512807) false = box27686_24_gram1607_left := by decide +kernel

private def box27686_24_gram1607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1607_run0 0 0 1 7 (-83406183512807) true).map Grid.toRows)
private def box27686_24_gram1607_right : Option (Grid 12) := box27686_24_gram1607_rightRows.map Grid.ofRows
private theorem box27686_24_gram1607_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1607_run0 0 0 1 7 (-83406183512807) true = box27686_24_gram1607_right := by decide +kernel

private def box27686_24_gram1608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1607_left.bind (run row27686Orientation.signs 12 0x84a78073403187a3507375a1a471a3716371437197317031))).map Grid.toRows)
private def box27686_24_gram1608_run0 : Option (Grid 12) := box27686_24_gram1608_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1608_run0_eq : (box27686_24_gram1607_left.bind (run row27686Orientation.signs 12 0x84a78073403187a3507375a1a471a3716371437197317031)) = box27686_24_gram1608_run0 := by decide +kernel

private theorem box27686_24_gram1608_run : box27686_24_gram1607_left.bind (run row27686Orientation.signs 12 0x84a78073403187a3507375a1a471a3716371437197317031) = box27686_24_gram1608_run0 :=
  box27686_24_gram1608_run0_eq

private def box27686_24_gram1608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1608_run0 0 0 1 10 (151587809946824) false).map Grid.toRows)
private def box27686_24_gram1608_left : Option (Grid 12) := box27686_24_gram1608_leftRows.map Grid.ofRows
private theorem box27686_24_gram1608_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1608_run0 0 0 1 10 (151587809946824) false = box27686_24_gram1608_left := by decide +kernel

private def box27686_24_gram1608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1608_run0 0 0 1 10 (151587809946824) true).map Grid.toRows)
private def box27686_24_gram1608_right : Option (Grid 12) := box27686_24_gram1608_rightRows.map Grid.ofRows
private theorem box27686_24_gram1608_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1608_run0 0 0 1 10 (151587809946824) true = box27686_24_gram1608_right := by decide +kernel

private def box27686_24_gram1609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1608_left.bind (run row27686Orientation.signs 11 0xa341984084a7a67587a3849375a1a471a051a3419840))).map Grid.toRows)
private def box27686_24_gram1609_run0 : Option (Grid 12) := box27686_24_gram1609_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1609_run0_eq : (box27686_24_gram1608_left.bind (run row27686Orientation.signs 11 0xa341984084a7a67587a3849375a1a471a051a3419840)) = box27686_24_gram1609_run0 := by decide +kernel

private theorem box27686_24_gram1609_run : box27686_24_gram1608_left.bind (run row27686Orientation.signs 11 0xa341984084a7a67587a3849375a1a471a051a3419840) = box27686_24_gram1609_run0 :=
  box27686_24_gram1609_run0_eq

private def box27686_24_gram1609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1609_run0 0 0 3 7 (48816410066278) false).map Grid.toRows)
private def box27686_24_gram1609_left : Option (Grid 12) := box27686_24_gram1609_leftRows.map Grid.ofRows
private theorem box27686_24_gram1609_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1609_run0 0 0 3 7 (48816410066278) false = box27686_24_gram1609_left := by decide +kernel

private def box27686_24_gram1609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1609_run0 0 0 3 7 (48816410066278) true).map Grid.toRows)
private def box27686_24_gram1609_right : Option (Grid 12) := box27686_24_gram1609_rightRows.map Grid.ofRows
private theorem box27686_24_gram1609_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1609_run0 0 0 3 7 (48816410066278) true = box27686_24_gram1609_right := by decide +kernel

private def box27686_24_gram1610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1609_left.bind (run row27686Orientation.signs 32 0x98b69873967186217621974086b996b861a596a390a3a621862186b961a596a381939873a2738273a65376929672635292a032a0a9409740914097a387a392a390a38793a9839873a27352732173a0736372a34140313270a940974087a3a073765391436372537143717031))).map Grid.toRows)
private def box27686_24_gram1610_run0 : Option (Grid 12) := box27686_24_gram1610_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1610_run0_eq : (box27686_24_gram1609_left.bind (run row27686Orientation.signs 32 0x98b69873967186217621974086b996b861a596a390a3a621862186b961a596a381939873a2738273a65376929672635292a032a0a9409740914097a387a392a390a38793a9839873a27352732173a0736372a34140313270a940974087a3a073765391436372537143717031)) = box27686_24_gram1610_run0 := by decide +kernel

private def box27686_24_gram1610_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1610_run0.bind (run row27686Orientation.signs 22 0x98b69873967186217621974086b996b861a596a390a3a621862186b961a596a381939873a2738273a6537692))).map Grid.toRows)
private def box27686_24_gram1610_run32 : Option (Grid 12) := box27686_24_gram1610_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1610_run32_eq : (box27686_24_gram1610_run0.bind (run row27686Orientation.signs 22 0x98b69873967186217621974086b996b861a596a390a3a621862186b961a596a381939873a2738273a6537692)) = box27686_24_gram1610_run32 := by decide +kernel

private theorem box27686_24_gram1610_run : box27686_24_gram1609_left.bind (run row27686Orientation.signs 54 0x98b69873967186217621974086b996b861a596a390a3a621862186b961a596a381939873a2738273a65376929672635292a032a0a9409740914097a387a392a390a38793a9839873a27352732173a0736372a34140313270a940974087a3a073765391436372537143717031) = box27686_24_gram1610_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x98b69873967186217621974086b996b861a596a390a3a621862186b961a596a381939873a2738273a65376929672635292a032a0a9409740914097a387a392a390a38793a9839873a27352732173a0736372a34140313270a940974087a3a073765391436372537143717031 box27686_24_gram1610_run0_eq (box27686_24_gram1610_run32_eq)

def box27686_24_gram1610 : Tree 12 := .close 54 0x98b69873967186217621974086b996b861a596a390a3a621862186b961a596a381939873a2738273a65376929672635292a032a0a9409740914097a387a392a390a38793a9839873a27352732173a0736372a34140313270a940974087a3a073765391436372537143717031
private theorem box27686_24_gram1610_checked : box27686_24_gram1610.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1609_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1610_run (by decide +kernel)

private def box27686_24_gram1611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1609_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762186b996b861a57692a621862192a086b961a596a38193978398738273a65396726352a9409740914087a392a390a38793a983a2735273217376536372a341403132a03270a9409740a07391436371537143717031))).map Grid.toRows)
private def box27686_24_gram1611_run0 : Option (Grid 12) := box27686_24_gram1611_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1611_run0_eq : (box27686_24_gram1609_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762186b996b861a57692a621862192a086b961a596a38193978398738273a65396726352a9409740914087a392a390a38793a983a2735273217376536372a341403132a03270a9409740a07391436371537143717031)) = box27686_24_gram1611_run0 := by decide +kernel

private def box27686_24_gram1611_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1611_run0.bind (run row27686Orientation.signs 18 0x63b996b8b39898b6637596718621762186b996b861a57692a621862192a086b961a596a3))).map Grid.toRows)
private def box27686_24_gram1611_run32 : Option (Grid 12) := box27686_24_gram1611_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1611_run32_eq : (box27686_24_gram1611_run0.bind (run row27686Orientation.signs 18 0x63b996b8b39898b6637596718621762186b996b861a57692a621862192a086b961a596a3)) = box27686_24_gram1611_run32 := by decide +kernel

private theorem box27686_24_gram1611_run : box27686_24_gram1609_right.bind (run row27686Orientation.signs 50 0x63b996b8b39898b6637596718621762186b996b861a57692a621862192a086b961a596a38193978398738273a65396726352a9409740914087a392a390a38793a983a2735273217376536372a341403132a03270a9409740a07391436371537143717031) = box27686_24_gram1611_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x63b996b8b39898b6637596718621762186b996b861a57692a621862192a086b961a596a38193978398738273a65396726352a9409740914087a392a390a38793a983a2735273217376536372a341403132a03270a9409740a07391436371537143717031 box27686_24_gram1611_run0_eq (box27686_24_gram1611_run32_eq)

def box27686_24_gram1611 : Tree 12 := .close 50 0x63b996b8b39898b6637596718621762186b996b861a57692a621862192a086b961a596a38193978398738273a65396726352a9409740914087a392a390a38793a983a2735273217376536372a341403132a03270a9409740a07391436371537143717031
private theorem box27686_24_gram1611_checked : box27686_24_gram1611.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1609_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1611_run (by decide +kernel)

def box27686_24_gram1609 : Tree 12 := .split 11 0xa341984084a7a67587a3849375a1a471a051a3419840 3 7 (48816410066278) box27686_24_gram1610 box27686_24_gram1611
private theorem box27686_24_gram1609_checked : box27686_24_gram1609.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1608_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1609_run box27686_24_gram1609_left_eq box27686_24_gram1609_right_eq box27686_24_gram1610_checked box27686_24_gram1611_checked

private def box27686_24_gram1612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1608_right.bind (run row27686Orientation.signs 30 0xa27332a0a27332a0a27332a0a94090a3a273a051a341503132a043a7a2735371a34132a0a940984084a743a7a675a273a07387a175a1a471a051a341))).map Grid.toRows)
private def box27686_24_gram1612_run0 : Option (Grid 12) := box27686_24_gram1612_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1612_run0_eq : (box27686_24_gram1608_right.bind (run row27686Orientation.signs 30 0xa27332a0a27332a0a27332a0a94090a3a273a051a341503132a043a7a2735371a34132a0a940984084a743a7a675a273a07387a175a1a471a051a341)) = box27686_24_gram1612_run0 := by decide +kernel

private theorem box27686_24_gram1612_run : box27686_24_gram1608_right.bind (run row27686Orientation.signs 30 0xa27332a0a27332a0a27332a0a94090a3a273a051a341503132a043a7a2735371a34132a0a940984084a743a7a675a273a07387a175a1a471a051a341) = box27686_24_gram1612_run0 :=
  box27686_24_gram1612_run0_eq

private def box27686_24_gram1612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1612_run0 0 0 3 7 (48816410066278) false).map Grid.toRows)
private def box27686_24_gram1612_left : Option (Grid 12) := box27686_24_gram1612_leftRows.map Grid.ofRows
private theorem box27686_24_gram1612_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1612_run0 0 0 3 7 (48816410066278) false = box27686_24_gram1612_left := by decide +kernel

private def box27686_24_gram1612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1612_run0 0 0 3 7 (48816410066278) true).map Grid.toRows)
private def box27686_24_gram1612_right : Option (Grid 12) := box27686_24_gram1612_rightRows.map Grid.ofRows
private theorem box27686_24_gram1612_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1612_run0 0 0 3 7 (48816410066278) true = box27686_24_gram1612_right := by decide +kernel

private def box27686_24_gram1613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1612_left.bind (run row27686Orientation.signs 32 0x862186b996b898b661a5819398739671a621862176219740914086b996a561a587a396a390a38193987395738273914396729571a3414031a62132a0a9409740914043a761a587a392a390a3a2732173a073a65376536352a341403132a03270a94043a75273a0736372703132a0))).map Grid.toRows)
private def box27686_24_gram1613_run0 : Option (Grid 12) := box27686_24_gram1613_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1613_run0_eq : (box27686_24_gram1612_left.bind (run row27686Orientation.signs 32 0x862186b996b898b661a5819398739671a621862176219740914086b996a561a587a396a390a38193987395738273914396729571a3414031a62132a0a9409740914043a761a587a392a390a3a2732173a073a65376536352a341403132a03270a94043a75273a0736372703132a0)) = box27686_24_gram1613_run0 := by decide +kernel

private def box27686_24_gram1613_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1613_run0.bind (run row27686Orientation.signs 23 0x862186b996b898b661a5819398739671a621862176219740914086b996a561a587a396a390a38193987395738273))).map Grid.toRows)
private def box27686_24_gram1613_run32 : Option (Grid 12) := box27686_24_gram1613_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1613_run32_eq : (box27686_24_gram1613_run0.bind (run row27686Orientation.signs 23 0x862186b996b898b661a5819398739671a621862176219740914086b996a561a587a396a390a38193987395738273)) = box27686_24_gram1613_run32 := by decide +kernel

private theorem box27686_24_gram1613_run : box27686_24_gram1612_left.bind (run row27686Orientation.signs 55 0x862186b996b898b661a5819398739671a621862176219740914086b996a561a587a396a390a38193987395738273914396729571a3414031a62132a0a9409740914043a761a587a392a390a3a2732173a073a65376536352a341403132a03270a94043a75273a0736372703132a0) = box27686_24_gram1613_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x862186b996b898b661a5819398739671a621862176219740914086b996a561a587a396a390a38193987395738273914396729571a3414031a62132a0a9409740914043a761a587a392a390a3a2732173a073a65376536352a341403132a03270a94043a75273a0736372703132a0 box27686_24_gram1613_run0_eq (box27686_24_gram1613_run32_eq)

def box27686_24_gram1613 : Tree 12 := .close 55 0x862186b996b898b661a5819398739671a621862176219740914086b996a561a587a396a390a38193987395738273914396729571a3414031a62132a0a9409740914043a761a587a392a390a3a2732173a073a65376536352a341403132a03270a94043a75273a0736372703132a0
private theorem box27686_24_gram1613_checked : box27686_24_gram1613.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1612_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1613_run (by decide +kernel)

private def box27686_24_gram1614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1612_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621974086b996a561a590a3819398739573827321739143a62132a0a94097409540914061a587a390a3a2732173a65396726352a34154315031403132a0974043a792a3a2735273a07376a263725371703132a0))).map Grid.toRows)
private def box27686_24_gram1614_run0 : Option (Grid 12) := box27686_24_gram1614_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1614_run0_eq : (box27686_24_gram1612_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621974086b996a561a590a3819398739573827321739143a62132a0a94097409540914061a587a390a3a2732173a65396726352a34154315031403132a0974043a792a3a2735273a07376a263725371703132a0)) = box27686_24_gram1614_run0 := by decide +kernel

private def box27686_24_gram1614_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1614_run0.bind (run row27686Orientation.signs 15 0x86b996b898b6967186217621974086b996a561a590a38193987395738273))).map Grid.toRows)
private def box27686_24_gram1614_run32 : Option (Grid 12) := box27686_24_gram1614_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1614_run32_eq : (box27686_24_gram1614_run0.bind (run row27686Orientation.signs 15 0x86b996b898b6967186217621974086b996a561a590a38193987395738273)) = box27686_24_gram1614_run32 := by decide +kernel

private theorem box27686_24_gram1614_run : box27686_24_gram1612_right.bind (run row27686Orientation.signs 47 0x86b996b898b6967186217621974086b996a561a590a3819398739573827321739143a62132a0a94097409540914061a587a390a3a2732173a65396726352a34154315031403132a0974043a792a3a2735273a07376a263725371703132a0) = box27686_24_gram1614_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x86b996b898b6967186217621974086b996a561a590a3819398739573827321739143a62132a0a94097409540914061a587a390a3a2732173a65396726352a34154315031403132a0974043a792a3a2735273a07376a263725371703132a0 box27686_24_gram1614_run0_eq (box27686_24_gram1614_run32_eq)

def box27686_24_gram1614 : Tree 12 := .close 47 0x86b996b898b6967186217621974086b996a561a590a3819398739573827321739143a62132a0a94097409540914061a587a390a3a2732173a65396726352a34154315031403132a0974043a792a3a2735273a07376a263725371703132a0
private theorem box27686_24_gram1614_checked : box27686_24_gram1614.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1612_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1614_run (by decide +kernel)

def box27686_24_gram1612 : Tree 12 := .split 30 0xa27332a0a27332a0a27332a0a94090a3a273a051a341503132a043a7a2735371a34132a0a940984084a743a7a675a273a07387a175a1a471a051a341 3 7 (48816410066278) box27686_24_gram1613 box27686_24_gram1614
private theorem box27686_24_gram1612_checked : box27686_24_gram1612.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1608_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1612_run box27686_24_gram1612_left_eq box27686_24_gram1612_right_eq box27686_24_gram1613_checked box27686_24_gram1614_checked

def box27686_24_gram1608 : Tree 12 := .split 12 0x84a78073403187a3507375a1a471a3716371437197317031 1 10 (151587809946824) box27686_24_gram1609 box27686_24_gram1612
private theorem box27686_24_gram1608_checked : box27686_24_gram1608.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1607_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1608_run box27686_24_gram1608_left_eq box27686_24_gram1608_right_eq box27686_24_gram1609_checked box27686_24_gram1612_checked

private def box27686_24_gram1615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1607_right.bind (run row27686Orientation.signs 3 0x637197317031))).map Grid.toRows)
private def box27686_24_gram1615_run0 : Option (Grid 12) := box27686_24_gram1615_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1615_run0_eq : (box27686_24_gram1607_right.bind (run row27686Orientation.signs 3 0x637197317031)) = box27686_24_gram1615_run0 := by decide +kernel

private theorem box27686_24_gram1615_run : box27686_24_gram1607_right.bind (run row27686Orientation.signs 3 0x637197317031) = box27686_24_gram1615_run0 :=
  box27686_24_gram1615_run0_eq

private def box27686_24_gram1615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1615_run0 0 0 1 10 (151587809946824) false).map Grid.toRows)
private def box27686_24_gram1615_left : Option (Grid 12) := box27686_24_gram1615_leftRows.map Grid.ofRows
private theorem box27686_24_gram1615_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1615_run0 0 0 1 10 (151587809946824) false = box27686_24_gram1615_left := by decide +kernel

private def box27686_24_gram1615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1615_run0 0 0 1 10 (151587809946824) true).map Grid.toRows)
private def box27686_24_gram1615_right : Option (Grid 12) := box27686_24_gram1615_rightRows.map Grid.ofRows
private theorem box27686_24_gram1615_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1615_run0 0 0 1 10 (151587809946824) true = box27686_24_gram1615_right := by decide +kernel

private def box27686_24_gram1616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1615_left.bind (run row27686Orientation.signs 5 0x87a375a182a1a471a371))).map Grid.toRows)
private def box27686_24_gram1616_run0 : Option (Grid 12) := box27686_24_gram1616_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1616_run0_eq : (box27686_24_gram1615_left.bind (run row27686Orientation.signs 5 0x87a375a182a1a471a371)) = box27686_24_gram1616_run0 := by decide +kernel

private theorem box27686_24_gram1616_run : box27686_24_gram1615_left.bind (run row27686Orientation.signs 5 0x87a375a182a1a471a371) = box27686_24_gram1616_run0 :=
  box27686_24_gram1616_run0_eq

private def box27686_24_gram1616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1616_run0 0 0 3 7 (48816410066278) false).map Grid.toRows)
private def box27686_24_gram1616_left : Option (Grid 12) := box27686_24_gram1616_leftRows.map Grid.ofRows
private theorem box27686_24_gram1616_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1616_run0 0 0 3 7 (48816410066278) false = box27686_24_gram1616_left := by decide +kernel

private def box27686_24_gram1616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1616_run0 0 0 3 7 (48816410066278) true).map Grid.toRows)
private def box27686_24_gram1616_right : Option (Grid 12) := box27686_24_gram1616_rightRows.map Grid.ofRows
private theorem box27686_24_gram1616_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1616_run0 0 0 3 7 (48816410066278) true = box27686_24_gram1616_right := by decide +kernel

private def box27686_24_gram1617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1616_left.bind (run row27686Orientation.signs 32 0x869186b996b898b661a5987391439671a6218621762186b943a761a587a381939873827391439671a341a62176219740914061a5904376a24031a621984084a743a761a587a38493a27321738073a6536352a34140313270984084a743a787a35273807391436372a3715371437170313270))).map Grid.toRows)
private def box27686_24_gram1617_run0 : Option (Grid 12) := box27686_24_gram1617_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1617_run0_eq : (box27686_24_gram1616_left.bind (run row27686Orientation.signs 32 0x869186b996b898b661a5987391439671a6218621762186b943a761a587a381939873827391439671a341a62176219740914061a5904376a24031a621984084a743a761a587a38493a27321738073a6536352a34140313270984084a743a787a35273807391436372a3715371437170313270)) = box27686_24_gram1617_run0 := by decide +kernel

private def box27686_24_gram1617_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1617_run0.bind (run row27686Orientation.signs 25 0x869186b996b898b661a5987391439671a6218621762186b943a761a587a381939873827391439671a341a621762197409140))).map Grid.toRows)
private def box27686_24_gram1617_run32 : Option (Grid 12) := box27686_24_gram1617_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1617_run32_eq : (box27686_24_gram1617_run0.bind (run row27686Orientation.signs 25 0x869186b996b898b661a5987391439671a6218621762186b943a761a587a381939873827391439671a341a621762197409140)) = box27686_24_gram1617_run32 := by decide +kernel

private theorem box27686_24_gram1617_run : box27686_24_gram1616_left.bind (run row27686Orientation.signs 57 0x869186b996b898b661a5987391439671a6218621762186b943a761a587a381939873827391439671a341a62176219740914061a5904376a24031a621984084a743a761a587a38493a27321738073a6536352a34140313270984084a743a787a35273807391436372a3715371437170313270) = box27686_24_gram1617_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x869186b996b898b661a5987391439671a6218621762186b943a761a587a381939873827391439671a341a62176219740914061a5904376a24031a621984084a743a761a587a38493a27321738073a6536352a34140313270984084a743a787a35273807391436372a3715371437170313270 box27686_24_gram1617_run0_eq (box27686_24_gram1617_run32_eq)

def box27686_24_gram1617 : Tree 12 := .close 57 0x869186b996b898b661a5987391439671a6218621762186b943a761a587a381939873827391439671a341a62176219740914061a5904376a24031a621984084a743a761a587a38493a27321738073a6536352a34140313270984084a743a787a35273807391436372a3715371437170313270
private theorem box27686_24_gram1617_checked : box27686_24_gram1617.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1616_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1617_run (by decide +kernel)

private def box27686_24_gram1618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1616_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621974086b961a5819398738273914390439671a62176219740914043a761a587a3a2739143904376a2a3414031a621984084a743a761a587a38493a2732173a6536352a34140313270984084a743a787a3527380736372a371537170313270))).map Grid.toRows)
private def box27686_24_gram1618_run0 : Option (Grid 12) := box27686_24_gram1618_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1618_run0_eq : (box27686_24_gram1616_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621974086b961a5819398738273914390439671a62176219740914043a761a587a3a2739143904376a2a3414031a621984084a743a761a587a38493a2732173a6536352a34140313270984084a743a787a3527380736372a371537170313270)) = box27686_24_gram1618_run0 := by decide +kernel

private def box27686_24_gram1618_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1618_run0.bind (run row27686Orientation.signs 21 0x86b996b898b6967186217621974086b961a5819398738273914390439671a62176219740914043a761a5))).map Grid.toRows)
private def box27686_24_gram1618_run32 : Option (Grid 12) := box27686_24_gram1618_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1618_run32_eq : (box27686_24_gram1618_run0.bind (run row27686Orientation.signs 21 0x86b996b898b6967186217621974086b961a5819398738273914390439671a62176219740914043a761a5)) = box27686_24_gram1618_run32 := by decide +kernel

private theorem box27686_24_gram1618_run : box27686_24_gram1616_right.bind (run row27686Orientation.signs 53 0x86b996b898b6967186217621974086b961a5819398738273914390439671a62176219740914043a761a587a3a2739143904376a2a3414031a621984084a743a761a587a38493a2732173a6536352a34140313270984084a743a787a3527380736372a371537170313270) = box27686_24_gram1618_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x86b996b898b6967186217621974086b961a5819398738273914390439671a62176219740914043a761a587a3a2739143904376a2a3414031a621984084a743a761a587a38493a2732173a6536352a34140313270984084a743a787a3527380736372a371537170313270 box27686_24_gram1618_run0_eq (box27686_24_gram1618_run32_eq)

def box27686_24_gram1618 : Tree 12 := .close 53 0x86b996b898b6967186217621974086b961a5819398738273914390439671a62176219740914043a761a587a3a2739143904376a2a3414031a621984084a743a761a587a38493a2732173a6536352a34140313270984084a743a787a3527380736372a371537170313270
private theorem box27686_24_gram1618_checked : box27686_24_gram1618.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1616_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1618_run (by decide +kernel)

def box27686_24_gram1616 : Tree 12 := .split 5 0x87a375a182a1a471a371 3 7 (48816410066278) box27686_24_gram1617 box27686_24_gram1618
private theorem box27686_24_gram1616_checked : box27686_24_gram1616.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1615_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1616_run box27686_24_gram1616_left_eq box27686_24_gram1616_right_eq box27686_24_gram1617_checked box27686_24_gram1618_checked

private def box27686_24_gram1619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1615_right.bind (run row27686Orientation.signs 17 0xa3414031a940984084a743a787a380a3a073a341403143a7a67587a175a1a471a341))).map Grid.toRows)
private def box27686_24_gram1619_run0 : Option (Grid 12) := box27686_24_gram1619_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1619_run0_eq : (box27686_24_gram1615_right.bind (run row27686Orientation.signs 17 0xa3414031a940984084a743a787a380a3a073a341403143a7a67587a175a1a471a341)) = box27686_24_gram1619_run0 := by decide +kernel

private theorem box27686_24_gram1619_run : box27686_24_gram1615_right.bind (run row27686Orientation.signs 17 0xa3414031a940984084a743a787a380a3a073a341403143a7a67587a175a1a471a341) = box27686_24_gram1619_run0 :=
  box27686_24_gram1619_run0_eq

private def box27686_24_gram1619_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1619_run0 0 0 3 7 (48816410066278) false).map Grid.toRows)
private def box27686_24_gram1619_left : Option (Grid 12) := box27686_24_gram1619_leftRows.map Grid.ofRows
private theorem box27686_24_gram1619_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1619_run0 0 0 3 7 (48816410066278) false = box27686_24_gram1619_left := by decide +kernel

private def box27686_24_gram1619_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1619_run0 0 0 3 7 (48816410066278) true).map Grid.toRows)
private def box27686_24_gram1619_right : Option (Grid 12) := box27686_24_gram1619_rightRows.map Grid.ofRows
private theorem box27686_24_gram1619_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1619_run0 0 0 3 7 (48816410066278) true = box27686_24_gram1619_right := by decide +kernel

private def box27686_24_gram1620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1619_left.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b996a561a596a38193987382739571a341a621a9409740914043a761a5a2732173a073a65391439043769296726352a3419731403192a03270a9409740914043a787a392a3a2735273a0739143904363725371437170313270))).map Grid.toRows)
private def box27686_24_gram1620_run0 : Option (Grid 12) := box27686_24_gram1620_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1620_run0_eq : (box27686_24_gram1619_left.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b996a561a596a38193987382739571a341a621a9409740914043a761a5a2732173a073a65391439043769296726352a3419731403192a03270a9409740914043a787a392a3a2735273a0739143904363725371437170313270)) = box27686_24_gram1620_run0 := by decide +kernel

private def box27686_24_gram1620_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1620_run0.bind (run row27686Orientation.signs 18 0x96b898b696718621762186b996a561a596a38193987382739571a341a621a94097409140))).map Grid.toRows)
private def box27686_24_gram1620_run32 : Option (Grid 12) := box27686_24_gram1620_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1620_run32_eq : (box27686_24_gram1620_run0.bind (run row27686Orientation.signs 18 0x96b898b696718621762186b996a561a596a38193987382739571a341a621a94097409140)) = box27686_24_gram1620_run32 := by decide +kernel

private theorem box27686_24_gram1620_run : box27686_24_gram1619_left.bind (run row27686Orientation.signs 50 0x96b898b696718621762186b996a561a596a38193987382739571a341a621a9409740914043a761a5a2732173a073a65391439043769296726352a3419731403192a03270a9409740914043a787a392a3a2735273a0739143904363725371437170313270) = box27686_24_gram1620_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x96b898b696718621762186b996a561a596a38193987382739571a341a621a9409740914043a761a5a2732173a073a65391439043769296726352a3419731403192a03270a9409740914043a787a392a3a2735273a0739143904363725371437170313270 box27686_24_gram1620_run0_eq (box27686_24_gram1620_run32_eq)

def box27686_24_gram1620 : Tree 12 := .close 50 0x96b898b696718621762186b996a561a596a38193987382739571a341a621a9409740914043a761a5a2732173a073a65391439043769296726352a3419731403192a03270a9409740914043a787a392a3a2735273a0739143904363725371437170313270
private theorem box27686_24_gram1620_checked : box27686_24_gram1620.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1619_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1620_run (by decide +kernel)

private def box27686_24_gram1621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1619_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b996a561a596a381939873827376929571a62192a0a940974061a587a3a2732173a073a6539143904363524031327043a7527363726371537170313270))).map Grid.toRows)
private def box27686_24_gram1621_run0 : Option (Grid 12) := box27686_24_gram1621_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1621_run0_eq : (box27686_24_gram1619_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b996a561a596a381939873827376929571a62192a0a940974061a587a3a2732173a073a6539143904363524031327043a7527363726371537170313270)) = box27686_24_gram1621_run0 := by decide +kernel

private def box27686_24_gram1621_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1621_run0.bind (run row27686Orientation.signs 4 0x96b898b696718621))).map Grid.toRows)
private def box27686_24_gram1621_run32 : Option (Grid 12) := box27686_24_gram1621_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1621_run32_eq : (box27686_24_gram1621_run0.bind (run row27686Orientation.signs 4 0x96b898b696718621)) = box27686_24_gram1621_run32 := by decide +kernel

private theorem box27686_24_gram1621_run : box27686_24_gram1619_right.bind (run row27686Orientation.signs 36 0x96b898b696718621762186b996a561a596a381939873827376929571a62192a0a940974061a587a3a2732173a073a6539143904363524031327043a7527363726371537170313270) = box27686_24_gram1621_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x96b898b696718621762186b996a561a596a381939873827376929571a62192a0a940974061a587a3a2732173a073a6539143904363524031327043a7527363726371537170313270 box27686_24_gram1621_run0_eq (box27686_24_gram1621_run32_eq)

def box27686_24_gram1621 : Tree 12 := .close 36 0x96b898b696718621762186b996a561a596a381939873827376929571a62192a0a940974061a587a3a2732173a073a6539143904363524031327043a7527363726371537170313270
private theorem box27686_24_gram1621_checked : box27686_24_gram1621.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1619_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1621_run (by decide +kernel)

def box27686_24_gram1619 : Tree 12 := .split 17 0xa3414031a940984084a743a787a380a3a073a341403143a7a67587a175a1a471a341 3 7 (48816410066278) box27686_24_gram1620 box27686_24_gram1621
private theorem box27686_24_gram1619_checked : box27686_24_gram1619.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1615_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1619_run box27686_24_gram1619_left_eq box27686_24_gram1619_right_eq box27686_24_gram1620_checked box27686_24_gram1621_checked

def box27686_24_gram1615 : Tree 12 := .split 3 0x637197317031 1 10 (151587809946824) box27686_24_gram1616 box27686_24_gram1619
private theorem box27686_24_gram1615_checked : box27686_24_gram1615.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1607_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1615_run box27686_24_gram1615_left_eq box27686_24_gram1615_right_eq box27686_24_gram1616_checked box27686_24_gram1619_checked

def box27686_24_gram1607 : Tree 12 := .split 2 0x92303270 1 7 (-83406183512807) box27686_24_gram1608 box27686_24_gram1615
theorem box27686_24_gram1607_checked : box27686_24_gram1607.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1606_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1607_run box27686_24_gram1607_left_eq box27686_24_gram1607_right_eq box27686_24_gram1608_checked box27686_24_gram1615_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
