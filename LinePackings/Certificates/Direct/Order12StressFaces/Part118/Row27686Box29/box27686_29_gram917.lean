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
private def box27686_29_gram917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram916_left.bind (run row27686Orientation.signs 6 0x973140319143a37143717031))).map Grid.toRows)
private def box27686_29_gram917_run0 : Option (Grid 12) := box27686_29_gram917_run0Rows.map Grid.ofRows
private theorem box27686_29_gram917_run0_eq : (box27686_29_gram916_left.bind (run row27686Orientation.signs 6 0x973140319143a37143717031)) = box27686_29_gram917_run0 := by decide +kernel

private theorem box27686_29_gram917_run : box27686_29_gram916_left.bind (run row27686Orientation.signs 6 0x973140319143a37143717031) = box27686_29_gram917_run0 :=
  box27686_29_gram917_run0_eq

private def box27686_29_gram917_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram917_run0 0 0 1 10 (130234901195555) false).map Grid.toRows)
private def box27686_29_gram917_left : Option (Grid 12) := box27686_29_gram917_leftRows.map Grid.ofRows
private theorem box27686_29_gram917_left_eq : splitChild? row27686Orientation.signs box27686_29_gram917_run0 0 0 1 10 (130234901195555) false = box27686_29_gram917_left := by decide +kernel

private def box27686_29_gram917_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram917_run0 0 0 1 10 (130234901195555) true).map Grid.toRows)
private def box27686_29_gram917_right : Option (Grid 12) := box27686_29_gram917_rightRows.map Grid.ofRows
private theorem box27686_29_gram917_right_eq : splitChild? row27686Orientation.signs box27686_29_gram917_run0 0 0 1 10 (130234901195555) true = box27686_29_gram917_right := by decide +kernel

private def box27686_29_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram917_left.bind (run row27686Orientation.signs 32 0xb562b28152b6b175b265b573b2738273b1738173b732b7a8b265b573b792ba328741b265b573b792b7a8b265b573ba81b781b398b19898a3b1938173874192a0a9409740b39898a392a390a39873a27352738173217387413270a9409740b794a0738471a05170515041503187a390a384938193a98397839873987154715371a341a9409740914087a3a07375a1a471a371a341))).map Grid.toRows)
private def box27686_29_gram918_run0 : Option (Grid 12) := box27686_29_gram918_run0Rows.map Grid.ofRows
private theorem box27686_29_gram918_run0_eq : (box27686_29_gram917_left.bind (run row27686Orientation.signs 32 0xb562b28152b6b175b265b573b2738273b1738173b732b7a8b265b573b792ba328741b265b573b792b7a8b265b573ba81b781b398b19898a3b1938173874192a0a9409740b39898a392a390a39873a27352738173217387413270a9409740b794a0738471a05170515041503187a390a384938193a98397839873987154715371a341a9409740914087a3a07375a1a471a371a341)) = box27686_29_gram918_run0 := by decide +kernel

private def box27686_29_gram918_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram918_run0.bind (run row27686Orientation.signs 32 0xb562b28152b6b175b265b573b2738273b1738173b732b7a8b265b573b792ba328741b265b573b792b7a8b265b573ba81b781b398b19898a3b1938173874192a0a9409740b39898a392a390a39873a27352738173))).map Grid.toRows)
private def box27686_29_gram918_run32 : Option (Grid 12) := box27686_29_gram918_run32Rows.map Grid.ofRows
private theorem box27686_29_gram918_run32_eq : (box27686_29_gram918_run0.bind (run row27686Orientation.signs 32 0xb562b28152b6b175b265b573b2738273b1738173b732b7a8b265b573b792ba328741b265b573b792b7a8b265b573ba81b781b398b19898a3b1938173874192a0a9409740b39898a392a390a39873a27352738173)) = box27686_29_gram918_run32 := by decide +kernel

private def box27686_29_gram918_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram918_run32.bind (run row27686Orientation.signs 10 0xb562b28152b6b175b265b573b2738273b1738173))).map Grid.toRows)
private def box27686_29_gram918_run64 : Option (Grid 12) := box27686_29_gram918_run64Rows.map Grid.ofRows
private theorem box27686_29_gram918_run64_eq : (box27686_29_gram918_run32.bind (run row27686Orientation.signs 10 0xb562b28152b6b175b265b573b2738273b1738173)) = box27686_29_gram918_run64 := by decide +kernel

private theorem box27686_29_gram918_run : box27686_29_gram917_left.bind (run row27686Orientation.signs 74 0xb562b28152b6b175b265b573b2738273b1738173b732b7a8b265b573b792ba328741b265b573b792b7a8b265b573ba81b781b398b19898a3b1938173874192a0a9409740b39898a392a390a39873a27352738173217387413270a9409740b794a0738471a05170515041503187a390a384938193a98397839873987154715371a341a9409740914087a3a07375a1a471a371a341) = box27686_29_gram918_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0xb562b28152b6b175b265b573b2738273b1738173b732b7a8b265b573b792ba328741b265b573b792b7a8b265b573ba81b781b398b19898a3b1938173874192a0a9409740b39898a392a390a39873a27352738173217387413270a9409740b794a0738471a05170515041503187a390a384938193a98397839873987154715371a341a9409740914087a3a07375a1a471a371a341 box27686_29_gram918_run0_eq (run_from_eq row27686Orientation.signs 32 10 0xb562b28152b6b175b265b573b2738273b1738173b732b7a8b265b573b792ba328741b265b573b792b7a8b265b573ba81b781b398b19898a3b1938173874192a0a9409740b39898a392a390a39873a27352738173 box27686_29_gram918_run32_eq (box27686_29_gram918_run64_eq))

def box27686_29_gram918 : Tree 12 := .close 74 0xb562b28152b6b175b265b573b2738273b1738173b732b7a8b265b573b792ba328741b265b573b792b7a8b265b573ba81b781b398b19898a3b1938173874192a0a9409740b39898a392a390a39873a27352738173217387413270a9409740b794a0738471a05170515041503187a390a384938193a98397839873987154715371a341a9409740914087a3a07375a1a471a371a341
private theorem box27686_29_gram918_checked : box27686_29_gram918.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram917_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram918_run (by decide +kernel)

private def box27686_29_gram919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram917_right.bind (run row27686Orientation.signs 13 0x98408493984080738471a34184a7a67587a387a175a1a471a341))).map Grid.toRows)
private def box27686_29_gram919_run0 : Option (Grid 12) := box27686_29_gram919_run0Rows.map Grid.ofRows
private theorem box27686_29_gram919_run0_eq : (box27686_29_gram917_right.bind (run row27686Orientation.signs 13 0x98408493984080738471a34184a7a67587a387a175a1a471a341)) = box27686_29_gram919_run0 := by decide +kernel

private theorem box27686_29_gram919_run : box27686_29_gram917_right.bind (run row27686Orientation.signs 13 0x98408493984080738471a34184a7a67587a387a175a1a471a341) = box27686_29_gram919_run0 :=
  box27686_29_gram919_run0_eq

private def box27686_29_gram919_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram919_run0 0 0 3 7 (15508197612838) false).map Grid.toRows)
private def box27686_29_gram919_left : Option (Grid 12) := box27686_29_gram919_leftRows.map Grid.ofRows
private theorem box27686_29_gram919_left_eq : splitChild? row27686Orientation.signs box27686_29_gram919_run0 0 0 3 7 (15508197612838) false = box27686_29_gram919_left := by decide +kernel

private def box27686_29_gram919_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram919_run0 0 0 3 7 (15508197612838) true).map Grid.toRows)
private def box27686_29_gram919_right : Option (Grid 12) := box27686_29_gram919_rightRows.map Grid.ofRows
private theorem box27686_29_gram919_right_eq : splitChild? row27686Orientation.signs box27686_29_gram919_run0 0 0 3 7 (15508197612838) true = box27686_29_gram919_right := by decide +kernel

private def box27686_29_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram919_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a59671a62161a5a621a940914061a5879398738273a653765363529740632090a3879398736052a940974087a3a983a27352732173a073a341503140313270a371537143717031))).map Grid.toRows)
private def box27686_29_gram920_run0 : Option (Grid 12) := box27686_29_gram920_run0Rows.map Grid.ofRows
private theorem box27686_29_gram920_run0_eq : (box27686_29_gram919_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a59671a62161a5a621a940914061a5879398738273a653765363529740632090a3879398736052a940974087a3a983a27352732173a073a341503140313270a371537143717031)) = box27686_29_gram920_run0 := by decide +kernel

private def box27686_29_gram920_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram920_run0.bind (run row27686Orientation.signs 10 0x61a5a62161a5a62161a5a62161a59671a62161a5))).map Grid.toRows)
private def box27686_29_gram920_run32 : Option (Grid 12) := box27686_29_gram920_run32Rows.map Grid.ofRows
private theorem box27686_29_gram920_run32_eq : (box27686_29_gram920_run0.bind (run row27686Orientation.signs 10 0x61a5a62161a5a62161a5a62161a59671a62161a5)) = box27686_29_gram920_run32 := by decide +kernel

private theorem box27686_29_gram920_run : box27686_29_gram919_left.bind (run row27686Orientation.signs 42 0x61a5a62161a5a62161a5a62161a59671a62161a5a621a940914061a5879398738273a653765363529740632090a3879398736052a940974087a3a983a27352732173a073a341503140313270a371537143717031) = box27686_29_gram920_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x61a5a62161a5a62161a5a62161a59671a62161a5a621a940914061a5879398738273a653765363529740632090a3879398736052a940974087a3a983a27352732173a073a341503140313270a371537143717031 box27686_29_gram920_run0_eq (box27686_29_gram920_run32_eq)

private def box27686_29_gram920_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram920_run32 0 0 1 7 (-91202914284632) false).map Grid.toRows)
private def box27686_29_gram920_left : Option (Grid 12) := box27686_29_gram920_leftRows.map Grid.ofRows
private theorem box27686_29_gram920_left_eq : splitChild? row27686Orientation.signs box27686_29_gram920_run32 0 0 1 7 (-91202914284632) false = box27686_29_gram920_left := by decide +kernel

private def box27686_29_gram920_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram920_run32 0 0 1 7 (-91202914284632) true).map Grid.toRows)
private def box27686_29_gram920_right : Option (Grid 12) := box27686_29_gram920_rightRows.map Grid.ofRows
private theorem box27686_29_gram920_right_eq : splitChild? row27686Orientation.signs box27686_29_gram920_run32 0 0 1 7 (-91202914284632) true = box27686_29_gram920_right := by decide +kernel

private def box27686_29_gram921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram920_left.bind (run row27686Orientation.signs 32 0x93a898b696a598a3a983987395739571a341a62186218270a940974086b996a561a597a387a396a395a390a380a3a983a27381732173a073807395439143a4715471a3716371537143717031a621))).map Grid.toRows)
private def box27686_29_gram921_run0 : Option (Grid 12) := box27686_29_gram921_run0Rows.map Grid.ofRows
private theorem box27686_29_gram921_run0_eq : (box27686_29_gram920_left.bind (run row27686Orientation.signs 32 0x93a898b696a598a3a983987395739571a341a62186218270a940974086b996a561a597a387a396a395a390a380a3a983a27381732173a073807395439143a4715471a3716371537143717031a621)) = box27686_29_gram921_run0 := by decide +kernel

private def box27686_29_gram921_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram921_run0.bind (run row27686Orientation.signs 7 0x93a898b696a598a3a98398739573))).map Grid.toRows)
private def box27686_29_gram921_run32 : Option (Grid 12) := box27686_29_gram921_run32Rows.map Grid.ofRows
private theorem box27686_29_gram921_run32_eq : (box27686_29_gram921_run0.bind (run row27686Orientation.signs 7 0x93a898b696a598a3a98398739573)) = box27686_29_gram921_run32 := by decide +kernel

private theorem box27686_29_gram921_run : box27686_29_gram920_left.bind (run row27686Orientation.signs 39 0x93a898b696a598a3a983987395739571a341a62186218270a940974086b996a561a597a387a396a395a390a380a3a983a27381732173a073807395439143a4715471a3716371537143717031a621) = box27686_29_gram921_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x93a898b696a598a3a983987395739571a341a62186218270a940974086b996a561a597a387a396a395a390a380a3a983a27381732173a073807395439143a4715471a3716371537143717031a621 box27686_29_gram921_run0_eq (box27686_29_gram921_run32_eq)

def box27686_29_gram921 : Tree 12 := .close 39 0x93a898b696a598a3a983987395739571a341a62186218270a940974086b996a561a597a387a396a395a390a380a3a983a27381732173a073807395439143a4715471a3716371537143717031a621
private theorem box27686_29_gram921_checked : box27686_29_gram921.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram920_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram921_run (by decide +kernel)

private def box27686_29_gram922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram920_right.bind (run row27686Orientation.signs 32 0x76907680974086b960a996b8a68598a387a390a39873967385738073769263526052857153718741a341804150314031862192a082703270a940974086b984a796a561a597a387a396a390a380a38493a983a273527381732173a0738073954375a196719571a4715471a3716371537143717031a621))).map Grid.toRows)
private def box27686_29_gram922_run0 : Option (Grid 12) := box27686_29_gram922_run0Rows.map Grid.ofRows
private theorem box27686_29_gram922_run0_eq : (box27686_29_gram920_right.bind (run row27686Orientation.signs 32 0x76907680974086b960a996b8a68598a387a390a39873967385738073769263526052857153718741a341804150314031862192a082703270a940974086b984a796a561a597a387a396a390a380a38493a983a273527381732173a0738073954375a196719571a4715471a3716371537143717031a621)) = box27686_29_gram922_run0 := by decide +kernel

private def box27686_29_gram922_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram922_run0.bind (run row27686Orientation.signs 27 0x76907680974086b960a996b8a68598a387a390a39873967385738073769263526052857153718741a341804150314031862192a08270))).map Grid.toRows)
private def box27686_29_gram922_run32 : Option (Grid 12) := box27686_29_gram922_run32Rows.map Grid.ofRows
private theorem box27686_29_gram922_run32_eq : (box27686_29_gram922_run0.bind (run row27686Orientation.signs 27 0x76907680974086b960a996b8a68598a387a390a39873967385738073769263526052857153718741a341804150314031862192a08270)) = box27686_29_gram922_run32 := by decide +kernel

private theorem box27686_29_gram922_run : box27686_29_gram920_right.bind (run row27686Orientation.signs 59 0x76907680974086b960a996b8a68598a387a390a39873967385738073769263526052857153718741a341804150314031862192a082703270a940974086b984a796a561a597a387a396a390a380a38493a983a273527381732173a0738073954375a196719571a4715471a3716371537143717031a621) = box27686_29_gram922_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x76907680974086b960a996b8a68598a387a390a39873967385738073769263526052857153718741a341804150314031862192a082703270a940974086b984a796a561a597a387a396a390a380a38493a983a273527381732173a0738073954375a196719571a4715471a3716371537143717031a621 box27686_29_gram922_run0_eq (box27686_29_gram922_run32_eq)

def box27686_29_gram922 : Tree 12 := .close 59 0x76907680974086b960a996b8a68598a387a390a39873967385738073769263526052857153718741a341804150314031862192a082703270a940974086b984a796a561a597a387a396a390a380a38493a983a273527381732173a0738073954375a196719571a4715471a3716371537143717031a621
private theorem box27686_29_gram922_checked : box27686_29_gram922.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram920_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram922_run (by decide +kernel)

def box27686_29_gram920 : Tree 12 := .split 42 0x61a5a62161a5a62161a5a62161a59671a62161a5a621a940914061a5879398738273a653765363529740632090a3879398736052a940974087a3a983a27352732173a073a341503140313270a371537143717031 1 7 (-91202914284632) box27686_29_gram921 box27686_29_gram922
private theorem box27686_29_gram920_checked : box27686_29_gram920.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram919_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram920_run box27686_29_gram920_left_eq box27686_29_gram920_right_eq box27686_29_gram921_checked box27686_29_gram922_checked

private def box27686_29_gram923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram919_right.bind (run row27686Orientation.signs 21 0x819398738471a9409740914090a352738173637240313270a94087a38493a983a073a371537143717031))).map Grid.toRows)
private def box27686_29_gram923_run0 : Option (Grid 12) := box27686_29_gram923_run0Rows.map Grid.ofRows
private theorem box27686_29_gram923_run0_eq : (box27686_29_gram919_right.bind (run row27686Orientation.signs 21 0x819398738471a9409740914090a352738173637240313270a94087a38493a983a073a371537143717031)) = box27686_29_gram923_run0 := by decide +kernel

private theorem box27686_29_gram923_run : box27686_29_gram919_right.bind (run row27686Orientation.signs 21 0x819398738471a9409740914090a352738173637240313270a94087a38493a983a073a371537143717031) = box27686_29_gram923_run0 :=
  box27686_29_gram923_run0_eq

private def box27686_29_gram923_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram923_run0 0 0 1 7 (-91202914284632) false).map Grid.toRows)
private def box27686_29_gram923_left : Option (Grid 12) := box27686_29_gram923_leftRows.map Grid.ofRows
private theorem box27686_29_gram923_left_eq : splitChild? row27686Orientation.signs box27686_29_gram923_run0 0 0 1 7 (-91202914284632) false = box27686_29_gram923_left := by decide +kernel

private def box27686_29_gram923_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram923_run0 0 0 1 7 (-91202914284632) true).map Grid.toRows)
private def box27686_29_gram923_right : Option (Grid 12) := box27686_29_gram923_rightRows.map Grid.ofRows
private theorem box27686_29_gram923_right_eq : splitChild? row27686Orientation.signs box27686_29_gram923_run0 0 0 1 7 (-91202914284632) true = box27686_29_gram923_right := by decide +kernel

private def box27686_29_gram924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram923_left.bind (run row27686Orientation.signs 32 0x409898b698a39673807398437692635284715371a34180414031862192a03270a940974086b961a597a387a396a392a382a390a38493a983a2738273527381732173a073a653635275a1a471a37163715371437187417031))).map Grid.toRows)
private def box27686_29_gram924_run0 : Option (Grid 12) := box27686_29_gram924_run0Rows.map Grid.ofRows
private theorem box27686_29_gram924_run0_eq : (box27686_29_gram923_left.bind (run row27686Orientation.signs 32 0x409898b698a39673807398437692635284715371a34180414031862192a03270a940974086b961a597a387a396a392a382a390a38493a983a2738273527381732173a073a653635275a1a471a37163715371437187417031)) = box27686_29_gram924_run0 := by decide +kernel

private def box27686_29_gram924_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram924_run0.bind (run row27686Orientation.signs 12 0x409898b698a39673807398437692635284715371a3418041))).map Grid.toRows)
private def box27686_29_gram924_run32 : Option (Grid 12) := box27686_29_gram924_run32Rows.map Grid.ofRows
private theorem box27686_29_gram924_run32_eq : (box27686_29_gram924_run0.bind (run row27686Orientation.signs 12 0x409898b698a39673807398437692635284715371a3418041)) = box27686_29_gram924_run32 := by decide +kernel

private theorem box27686_29_gram924_run : box27686_29_gram923_left.bind (run row27686Orientation.signs 44 0x409898b698a39673807398437692635284715371a34180414031862192a03270a940974086b961a597a387a396a392a382a390a38493a983a2738273527381732173a073a653635275a1a471a37163715371437187417031) = box27686_29_gram924_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x409898b698a39673807398437692635284715371a34180414031862192a03270a940974086b961a597a387a396a392a382a390a38493a983a2738273527381732173a073a653635275a1a471a37163715371437187417031 box27686_29_gram924_run0_eq (box27686_29_gram924_run32_eq)

def box27686_29_gram924 : Tree 12 := .close 44 0x409898b698a39673807398437692635284715371a34180414031862192a03270a940974086b961a597a387a396a392a382a390a38493a983a2738273527381732173a073a653635275a1a471a37163715371437187417031
private theorem box27686_29_gram924_checked : box27686_29_gram924.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram923_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram924_run (by decide +kernel)

private def box27686_29_gram925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram923_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b861a598a396a3a98398738673827381732173a65376929672635253718741a34192a03270a940a67597a387a390a3a983a2735273a07375a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_29_gram925_run0 : Option (Grid 12) := box27686_29_gram925_run0Rows.map Grid.ofRows
private theorem box27686_29_gram925_run0_eq : (box27686_29_gram923_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b861a598a396a3a98398738673827381732173a65376929672635253718741a34192a03270a940a67597a387a390a3a983a2735273a07375a1a471a3716371537143717031)) = box27686_29_gram925_run0 := by decide +kernel

private def box27686_29_gram925_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram925_run0.bind (run row27686Orientation.signs 7 0x81628132826186b996b861a598a3))).map Grid.toRows)
private def box27686_29_gram925_run32 : Option (Grid 12) := box27686_29_gram925_run32Rows.map Grid.ofRows
private theorem box27686_29_gram925_run32_eq : (box27686_29_gram925_run0.bind (run row27686Orientation.signs 7 0x81628132826186b996b861a598a3)) = box27686_29_gram925_run32 := by decide +kernel

private theorem box27686_29_gram925_run : box27686_29_gram923_right.bind (run row27686Orientation.signs 39 0x81628132826186b996b861a598a396a3a98398738673827381732173a65376929672635253718741a34192a03270a940a67597a387a390a3a983a2735273a07375a1a471a3716371537143717031) = box27686_29_gram925_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x81628132826186b996b861a598a396a3a98398738673827381732173a65376929672635253718741a34192a03270a940a67597a387a390a3a983a2735273a07375a1a471a3716371537143717031 box27686_29_gram925_run0_eq (box27686_29_gram925_run32_eq)

def box27686_29_gram925 : Tree 12 := .close 39 0x81628132826186b996b861a598a396a3a98398738673827381732173a65376929672635253718741a34192a03270a940a67597a387a390a3a983a2735273a07375a1a471a3716371537143717031
private theorem box27686_29_gram925_checked : box27686_29_gram925.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram923_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram925_run (by decide +kernel)

def box27686_29_gram923 : Tree 12 := .split 21 0x819398738471a9409740914090a352738173637240313270a94087a38493a983a073a371537143717031 1 7 (-91202914284632) box27686_29_gram924 box27686_29_gram925
private theorem box27686_29_gram923_checked : box27686_29_gram923.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram919_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram923_run box27686_29_gram923_left_eq box27686_29_gram923_right_eq box27686_29_gram924_checked box27686_29_gram925_checked

def box27686_29_gram919 : Tree 12 := .split 13 0x98408493984080738471a34184a7a67587a387a175a1a471a341 3 7 (15508197612838) box27686_29_gram920 box27686_29_gram923
private theorem box27686_29_gram919_checked : box27686_29_gram919.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram917_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram919_run box27686_29_gram919_left_eq box27686_29_gram919_right_eq box27686_29_gram920_checked box27686_29_gram923_checked

def box27686_29_gram917 : Tree 12 := .split 6 0x973140319143a37143717031 1 10 (130234901195555) box27686_29_gram918 box27686_29_gram919
theorem box27686_29_gram917_checked : box27686_29_gram917.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram916_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram917_run box27686_29_gram917_left_eq box27686_29_gram917_right_eq box27686_29_gram918_checked box27686_29_gram919_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
