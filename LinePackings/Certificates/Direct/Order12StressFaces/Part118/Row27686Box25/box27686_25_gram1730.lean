module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram1730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1712_right.bind (run row27686Orientation.signs 4 0x9230914343713270))).map Grid.toRows)
private def box27686_25_gram1730_run0 : Option (Grid 12) := box27686_25_gram1730_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1730_run0_eq : (box27686_25_gram1712_right.bind (run row27686Orientation.signs 4 0x9230914343713270)) = box27686_25_gram1730_run0 := by decide +kernel

private theorem box27686_25_gram1730_run : box27686_25_gram1712_right.bind (run row27686Orientation.signs 4 0x9230914343713270) = box27686_25_gram1730_run0 :=
  box27686_25_gram1730_run0_eq

private def box27686_25_gram1730_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1730_run0 0 0 1 7 (-83839848594067) false).map Grid.toRows)
private def box27686_25_gram1730_left : Option (Grid 12) := box27686_25_gram1730_leftRows.map Grid.ofRows
private theorem box27686_25_gram1730_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1730_run0 0 0 1 7 (-83839848594067) false = box27686_25_gram1730_left := by decide +kernel

private def box27686_25_gram1730_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1730_run0 0 0 1 7 (-83839848594067) true).map Grid.toRows)
private def box27686_25_gram1730_right : Option (Grid 12) := box27686_25_gram1730_rightRows.map Grid.ofRows
private theorem box27686_25_gram1730_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1730_run0 0 0 1 7 (-83839848594067) true = box27686_25_gram1730_right := by decide +kernel

private def box27686_25_gram1731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1730_left.bind (run row27686Orientation.signs 14 0x8073503153715431403132705073975375a1a4714371327175317031))).map Grid.toRows)
private def box27686_25_gram1731_run0 : Option (Grid 12) := box27686_25_gram1731_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1731_run0_eq : (box27686_25_gram1730_left.bind (run row27686Orientation.signs 14 0x8073503153715431403132705073975375a1a4714371327175317031)) = box27686_25_gram1731_run0 := by decide +kernel

private theorem box27686_25_gram1731_run : box27686_25_gram1730_left.bind (run row27686Orientation.signs 14 0x8073503153715431403132705073975375a1a4714371327175317031) = box27686_25_gram1731_run0 :=
  box27686_25_gram1731_run0_eq

private def box27686_25_gram1731_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1731_run0 0 0 1 10 (151885685685651) false).map Grid.toRows)
private def box27686_25_gram1731_left : Option (Grid 12) := box27686_25_gram1731_leftRows.map Grid.ofRows
private theorem box27686_25_gram1731_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1731_run0 0 0 1 10 (151885685685651) false = box27686_25_gram1731_left := by decide +kernel

private def box27686_25_gram1731_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1731_run0 0 0 1 10 (151885685685651) true).map Grid.toRows)
private def box27686_25_gram1731_right : Option (Grid 12) := box27686_25_gram1731_rightRows.map Grid.ofRows
private theorem box27686_25_gram1731_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1731_run0 0 0 1 10 (151885685685651) true = box27686_25_gram1731_right := by decide +kernel

private def box27686_25_gram1732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1731_left.bind (run row27686Orientation.signs 12 0x9840849380737051a341984084a787a375a1a471a051a341))).map Grid.toRows)
private def box27686_25_gram1732_run0 : Option (Grid 12) := box27686_25_gram1732_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1732_run0_eq : (box27686_25_gram1731_left.bind (run row27686Orientation.signs 12 0x9840849380737051a341984084a787a375a1a471a051a341)) = box27686_25_gram1732_run0 := by decide +kernel

private theorem box27686_25_gram1732_run : box27686_25_gram1731_left.bind (run row27686Orientation.signs 12 0x9840849380737051a341984084a787a375a1a471a051a341) = box27686_25_gram1732_run0 :=
  box27686_25_gram1732_run0_eq

private def box27686_25_gram1732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1732_run0 0 0 3 7 (61007627871623) false).map Grid.toRows)
private def box27686_25_gram1732_left : Option (Grid 12) := box27686_25_gram1732_leftRows.map Grid.ofRows
private theorem box27686_25_gram1732_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1732_run0 0 0 3 7 (61007627871623) false = box27686_25_gram1732_left := by decide +kernel

private def box27686_25_gram1732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1732_run0 0 0 3 7 (61007627871623) true).map Grid.toRows)
private def box27686_25_gram1732_right : Option (Grid 12) := box27686_25_gram1732_rightRows.map Grid.ofRows
private theorem box27686_25_gram1732_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1732_run0 0 0 3 7 (61007627871623) true = box27686_25_gram1732_right := by decide +kernel

private def box27686_25_gram1733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1732_left.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b896a561a58271a621862161a587938193987395738271a62197409540914061a590a387938273a65376536352a94087a3a9839873a27352732173a07390736372a341503140313270974087a3765391436372537143717031))).map Grid.toRows)
private def box27686_25_gram1733_run0 : Option (Grid 12) := box27686_25_gram1733_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1733_run0_eq : (box27686_25_gram1732_left.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b896a561a58271a621862161a587938193987395738271a62197409540914061a590a387938273a65376536352a94087a3a9839873a27352732173a07390736372a341503140313270974087a3765391436372537143717031)) = box27686_25_gram1733_run0 := by decide +kernel

private def box27686_25_gram1733_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1733_run0.bind (run row27686Orientation.signs 18 0x98b696718621762186b996b896a561a58271a621862161a587938193987395738271a621))).map Grid.toRows)
private def box27686_25_gram1733_run32 : Option (Grid 12) := box27686_25_gram1733_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1733_run32_eq : (box27686_25_gram1733_run0.bind (run row27686Orientation.signs 18 0x98b696718621762186b996b896a561a58271a621862161a587938193987395738271a621)) = box27686_25_gram1733_run32 := by decide +kernel

private theorem box27686_25_gram1733_run : box27686_25_gram1732_left.bind (run row27686Orientation.signs 50 0x98b696718621762186b996b896a561a58271a621862161a587938193987395738271a62197409540914061a590a387938273a65376536352a94087a3a9839873a27352732173a07390736372a341503140313270974087a3765391436372537143717031) = box27686_25_gram1733_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x98b696718621762186b996b896a561a58271a621862161a587938193987395738271a62197409540914061a590a387938273a65376536352a94087a3a9839873a27352732173a07390736372a341503140313270974087a3765391436372537143717031 box27686_25_gram1733_run0_eq (box27686_25_gram1733_run32_eq)

def box27686_25_gram1733 : Tree 12 := .close 50 0x98b696718621762186b996b896a561a58271a621862161a587938193987395738271a62197409540914061a590a387938273a65376536352a94087a3a9839873a27352732173a07390736372a341503140313270974087a3765391436372537143717031
private theorem box27686_25_gram1733_checked : box27686_25_gram1733.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1732_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1733_run (by decide +kernel)

private def box27686_25_gram1734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1732_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762186b961a5967581939873957382739671a621762182a0974061a590738073a621974061a587a3a2732173a65376536352403132705273914363725371437132717051753170313270))).map Grid.toRows)
private def box27686_25_gram1734_run0 : Option (Grid 12) := box27686_25_gram1734_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1734_run0_eq : (box27686_25_gram1732_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762186b961a5967581939873957382739671a621762182a0974061a590738073a621974061a587a3a2732173a65376536352403132705273914363725371437132717051753170313270)) = box27686_25_gram1734_run0 := by decide +kernel

private def box27686_25_gram1734_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1734_run0.bind (run row27686Orientation.signs 10 0x86b996b898b696718621762186b961a596758193))).map Grid.toRows)
private def box27686_25_gram1734_run32 : Option (Grid 12) := box27686_25_gram1734_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1734_run32_eq : (box27686_25_gram1734_run0.bind (run row27686Orientation.signs 10 0x86b996b898b696718621762186b961a596758193)) = box27686_25_gram1734_run32 := by decide +kernel

private theorem box27686_25_gram1734_run : box27686_25_gram1732_right.bind (run row27686Orientation.signs 42 0x86b996b898b696718621762186b961a5967581939873957382739671a621762182a0974061a590738073a621974061a587a3a2732173a65376536352403132705273914363725371437132717051753170313270) = box27686_25_gram1734_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x86b996b898b696718621762186b961a5967581939873957382739671a621762182a0974061a590738073a621974061a587a3a2732173a65376536352403132705273914363725371437132717051753170313270 box27686_25_gram1734_run0_eq (box27686_25_gram1734_run32_eq)

def box27686_25_gram1734 : Tree 12 := .close 42 0x86b996b898b696718621762186b961a5967581939873957382739671a621762182a0974061a590738073a621974061a587a3a2732173a65376536352403132705273914363725371437132717051753170313270
private theorem box27686_25_gram1734_checked : box27686_25_gram1734.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1732_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1734_run (by decide +kernel)

def box27686_25_gram1732 : Tree 12 := .split 12 0x9840849380737051a341984084a787a375a1a471a051a341 3 7 (61007627871623) box27686_25_gram1733 box27686_25_gram1734
private theorem box27686_25_gram1732_checked : box27686_25_gram1732.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1731_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1732_run box27686_25_gram1732_left_eq box27686_25_gram1732_right_eq box27686_25_gram1733_checked box27686_25_gram1734_checked

private def box27686_25_gram1735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1731_right.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a596718261a621862186b996b898b661a59671a6218621762186b961a581939873a2738273217391439671a621762132a0974043a761a59143a451a34154314031a62143a761a587a390a3a2732173a451a3415431a62132a0a94043a761a5a2732173a6536352a451a3415431403132a043a7a27352736372a451a0517051a3415431503132a043a790a3a27376a25371a451a341543132a0a940984084a743a7a67587a380a3a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_25_gram1735_run0 : Option (Grid 12) := box27686_25_gram1735_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1735_run0_eq : (box27686_25_gram1731_right.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a596718261a621862186b996b898b661a59671a6218621762186b961a581939873a2738273217391439671a621762132a0974043a761a59143a451a34154314031a62143a761a587a390a3a2732173a451a3415431a62132a0a94043a761a5a2732173a6536352a451a3415431403132a043a7a27352736372a451a0517051a3415431503132a043a790a3a27376a25371a451a341543132a0a940984084a743a7a67587a380a3a273a07375a1a471a051a341)) = box27686_25_gram1735_run0 := by decide +kernel

private def box27686_25_gram1735_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1735_run0.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a596718261a621862186b996b898b661a59671a6218621762186b961a581939873a2738273217391439671a621762132a0974043a761a59143a451a34154314031a62143a761a587a390a3a2732173a451a3415431a62132a0a94043a761a5a2732173a6536352a451a3415431403132a043a7))).map Grid.toRows)
private def box27686_25_gram1735_run32 : Option (Grid 12) := box27686_25_gram1735_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1735_run32_eq : (box27686_25_gram1735_run0.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a596718261a621862186b996b898b661a59671a6218621762186b961a581939873a2738273217391439671a621762132a0974043a761a59143a451a34154314031a62143a761a587a390a3a2732173a451a3415431a62132a0a94043a761a5a2732173a6536352a451a3415431403132a043a7)) = box27686_25_gram1735_run32 := by decide +kernel

private def box27686_25_gram1735_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1735_run32.bind (run row27686Orientation.signs 31 0x8691862186b996b898b661a596718261a621862186b996b898b661a59671a6218621762186b961a581939873a2738273217391439671a621762132a09740))).map Grid.toRows)
private def box27686_25_gram1735_run64 : Option (Grid 12) := box27686_25_gram1735_run64Rows.map Grid.ofRows
private theorem box27686_25_gram1735_run64_eq : (box27686_25_gram1735_run32.bind (run row27686Orientation.signs 31 0x8691862186b996b898b661a596718261a621862186b996b898b661a59671a6218621762186b961a581939873a2738273217391439671a621762132a09740)) = box27686_25_gram1735_run64 := by decide +kernel

private theorem box27686_25_gram1735_run : box27686_25_gram1731_right.bind (run row27686Orientation.signs 95 0x8691862186b996b898b661a596718261a621862186b996b898b661a59671a6218621762186b961a581939873a2738273217391439671a621762132a0974043a761a59143a451a34154314031a62143a761a587a390a3a2732173a451a3415431a62132a0a94043a761a5a2732173a6536352a451a3415431403132a043a7a27352736372a451a0517051a3415431503132a043a790a3a27376a25371a451a341543132a0a940984084a743a7a67587a380a3a273a07375a1a471a051a341) = box27686_25_gram1735_run64 :=
  run_from_eq row27686Orientation.signs 32 63 0x8691862186b996b898b661a596718261a621862186b996b898b661a59671a6218621762186b961a581939873a2738273217391439671a621762132a0974043a761a59143a451a34154314031a62143a761a587a390a3a2732173a451a3415431a62132a0a94043a761a5a2732173a6536352a451a3415431403132a043a7a27352736372a451a0517051a3415431503132a043a790a3a27376a25371a451a341543132a0a940984084a743a7a67587a380a3a273a07375a1a471a051a341 box27686_25_gram1735_run0_eq (run_from_eq row27686Orientation.signs 32 31 0x8691862186b996b898b661a596718261a621862186b996b898b661a59671a6218621762186b961a581939873a2738273217391439671a621762132a0974043a761a59143a451a34154314031a62143a761a587a390a3a2732173a451a3415431a62132a0a94043a761a5a2732173a6536352a451a3415431403132a043a7 box27686_25_gram1735_run32_eq (box27686_25_gram1735_run64_eq))

def box27686_25_gram1735 : Tree 12 := .close 95 0x8691862186b996b898b661a596718261a621862186b996b898b661a59671a6218621762186b961a581939873a2738273217391439671a621762132a0974043a761a59143a451a34154314031a62143a761a587a390a3a2732173a451a3415431a62132a0a94043a761a5a2732173a6536352a451a3415431403132a043a7a27352736372a451a0517051a3415431503132a043a790a3a27376a25371a451a341543132a0a940984084a743a7a67587a380a3a273a07375a1a471a051a341
private theorem box27686_25_gram1735_checked : box27686_25_gram1735.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1731_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1735_run (by decide +kernel)

def box27686_25_gram1731 : Tree 12 := .split 14 0x8073503153715431403132705073975375a1a4714371327175317031 1 10 (151885685685651) box27686_25_gram1732 box27686_25_gram1735
private theorem box27686_25_gram1731_checked : box27686_25_gram1731.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1730_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1731_run box27686_25_gram1731_left_eq box27686_25_gram1731_right_eq box27686_25_gram1732_checked box27686_25_gram1735_checked

private def box27686_25_gram1736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1730_right.bind (run row27686Orientation.signs 5 0x63723270637197417031))).map Grid.toRows)
private def box27686_25_gram1736_run0 : Option (Grid 12) := box27686_25_gram1736_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1736_run0_eq : (box27686_25_gram1730_right.bind (run row27686Orientation.signs 5 0x63723270637197417031)) = box27686_25_gram1736_run0 := by decide +kernel

private theorem box27686_25_gram1736_run : box27686_25_gram1730_right.bind (run row27686Orientation.signs 5 0x63723270637197417031) = box27686_25_gram1736_run0 :=
  box27686_25_gram1736_run0_eq

private def box27686_25_gram1736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1736_run0 0 0 1 10 (151885685685651) false).map Grid.toRows)
private def box27686_25_gram1736_left : Option (Grid 12) := box27686_25_gram1736_leftRows.map Grid.ofRows
private theorem box27686_25_gram1736_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1736_run0 0 0 1 10 (151885685685651) false = box27686_25_gram1736_left := by decide +kernel

private def box27686_25_gram1736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1736_run0 0 0 1 10 (151885685685651) true).map Grid.toRows)
private def box27686_25_gram1736_right : Option (Grid 12) := box27686_25_gram1736_rightRows.map Grid.ofRows
private theorem box27686_25_gram1736_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1736_run0 0 0 1 10 (151885685685651) true = box27686_25_gram1736_right := by decide +kernel

private def box27686_25_gram1737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1736_left.bind (run row27686Orientation.signs 7 0xa07376535371a34175a182a1a471))).map Grid.toRows)
private def box27686_25_gram1737_run0 : Option (Grid 12) := box27686_25_gram1737_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1737_run0_eq : (box27686_25_gram1736_left.bind (run row27686Orientation.signs 7 0xa07376535371a34175a182a1a471)) = box27686_25_gram1737_run0 := by decide +kernel

private theorem box27686_25_gram1737_run : box27686_25_gram1736_left.bind (run row27686Orientation.signs 7 0xa07376535371a34175a182a1a471) = box27686_25_gram1737_run0 :=
  box27686_25_gram1737_run0_eq

private def box27686_25_gram1737_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1737_run0 0 0 3 7 (61007627871623) false).map Grid.toRows)
private def box27686_25_gram1737_left : Option (Grid 12) := box27686_25_gram1737_leftRows.map Grid.ofRows
private theorem box27686_25_gram1737_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1737_run0 0 0 3 7 (61007627871623) false = box27686_25_gram1737_left := by decide +kernel

private def box27686_25_gram1737_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1737_run0 0 0 3 7 (61007627871623) true).map Grid.toRows)
private def box27686_25_gram1737_right : Option (Grid 12) := box27686_25_gram1737_rightRows.map Grid.ofRows
private theorem box27686_25_gram1737_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1737_run0 0 0 3 7 (61007627871623) true = box27686_25_gram1737_right := by decide +kernel

private def box27686_25_gram1738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1737_left.bind (run row27686Orientation.signs 32 0x9762769196719761762192a096b898b661a592a398739671a62186217621974086b961a5819398739143904396714031a6217621a9409740914043a761a58793a27382739143904376a2a62161a587a3a3414031a6219840974084a743a761a587a38493a27321738073a65390436352a34140313270984084a743a787a3527380736372a371537170313270))).map Grid.toRows)
private def box27686_25_gram1738_run0 : Option (Grid 12) := box27686_25_gram1738_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1738_run0_eq : (box27686_25_gram1737_left.bind (run row27686Orientation.signs 32 0x9762769196719761762192a096b898b661a592a398739671a62186217621974086b961a5819398739143904396714031a6217621a9409740914043a761a58793a27382739143904376a2a62161a587a3a3414031a6219840974084a743a761a587a38493a27321738073a65390436352a34140313270984084a743a787a3527380736372a371537170313270)) = box27686_25_gram1738_run0 := by decide +kernel

private def box27686_25_gram1738_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1738_run0.bind (run row27686Orientation.signs 32 0x9762769196719761762192a096b898b661a592a398739671a62186217621974086b961a5819398739143904396714031a6217621a9409740914043a761a58793a27382739143904376a2a621))).map Grid.toRows)
private def box27686_25_gram1738_run32 : Option (Grid 12) := box27686_25_gram1738_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1738_run32_eq : (box27686_25_gram1738_run0.bind (run row27686Orientation.signs 32 0x9762769196719761762192a096b898b661a592a398739671a62186217621974086b961a5819398739143904396714031a6217621a9409740914043a761a58793a27382739143904376a2a621)) = box27686_25_gram1738_run32 := by decide +kernel

private def box27686_25_gram1738_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1738_run32.bind (run row27686Orientation.signs 6 0x9762769196719761762192a0))).map Grid.toRows)
private def box27686_25_gram1738_run64 : Option (Grid 12) := box27686_25_gram1738_run64Rows.map Grid.ofRows
private theorem box27686_25_gram1738_run64_eq : (box27686_25_gram1738_run32.bind (run row27686Orientation.signs 6 0x9762769196719761762192a0)) = box27686_25_gram1738_run64 := by decide +kernel

private theorem box27686_25_gram1738_run : box27686_25_gram1737_left.bind (run row27686Orientation.signs 70 0x9762769196719761762192a096b898b661a592a398739671a62186217621974086b961a5819398739143904396714031a6217621a9409740914043a761a58793a27382739143904376a2a62161a587a3a3414031a6219840974084a743a761a587a38493a27321738073a65390436352a34140313270984084a743a787a3527380736372a371537170313270) = box27686_25_gram1738_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x9762769196719761762192a096b898b661a592a398739671a62186217621974086b961a5819398739143904396714031a6217621a9409740914043a761a58793a27382739143904376a2a62161a587a3a3414031a6219840974084a743a761a587a38493a27321738073a65390436352a34140313270984084a743a787a3527380736372a371537170313270 box27686_25_gram1738_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x9762769196719761762192a096b898b661a592a398739671a62186217621974086b961a5819398739143904396714031a6217621a9409740914043a761a58793a27382739143904376a2a621 box27686_25_gram1738_run32_eq (box27686_25_gram1738_run64_eq))

def box27686_25_gram1738 : Tree 12 := .close 70 0x9762769196719761762192a096b898b661a592a398739671a62186217621974086b961a5819398739143904396714031a6217621a9409740914043a761a58793a27382739143904376a2a62161a587a3a3414031a6219840974084a743a761a587a38493a27321738073a65390436352a34140313270984084a743a787a3527380736372a371537170313270
private theorem box27686_25_gram1738_checked : box27686_25_gram1738.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1737_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1738_run (by decide +kernel)

private def box27686_25_gram1739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1737_right.bind (run row27686Orientation.signs 32 0x409884a798b696718761862186b996b898b661a59671a6218621762186b961a5819398739671a6217621974061a54031a62143a761a5a621984084a761a587a387938493a6536352a34198409740a273827352732173807376539143904363724031327084a743a787a3a37153717031))).map Grid.toRows)
private def box27686_25_gram1739_run0 : Option (Grid 12) := box27686_25_gram1739_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1739_run0_eq : (box27686_25_gram1737_right.bind (run row27686Orientation.signs 32 0x409884a798b696718761862186b996b898b661a59671a6218621762186b961a5819398739671a6217621974061a54031a62143a761a5a621984084a761a587a387938493a6536352a34198409740a273827352732173807376539143904363724031327084a743a787a3a37153717031)) = box27686_25_gram1739_run0 := by decide +kernel

private def box27686_25_gram1739_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1739_run0.bind (run row27686Orientation.signs 24 0x409884a798b696718761862186b996b898b661a59671a6218621762186b961a5819398739671a6217621974061a54031))).map Grid.toRows)
private def box27686_25_gram1739_run32 : Option (Grid 12) := box27686_25_gram1739_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1739_run32_eq : (box27686_25_gram1739_run0.bind (run row27686Orientation.signs 24 0x409884a798b696718761862186b996b898b661a59671a6218621762186b961a5819398739671a6217621974061a54031)) = box27686_25_gram1739_run32 := by decide +kernel

private theorem box27686_25_gram1739_run : box27686_25_gram1737_right.bind (run row27686Orientation.signs 56 0x409884a798b696718761862186b996b898b661a59671a6218621762186b961a5819398739671a6217621974061a54031a62143a761a5a621984084a761a587a387938493a6536352a34198409740a273827352732173807376539143904363724031327084a743a787a3a37153717031) = box27686_25_gram1739_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x409884a798b696718761862186b996b898b661a59671a6218621762186b961a5819398739671a6217621974061a54031a62143a761a5a621984084a761a587a387938493a6536352a34198409740a273827352732173807376539143904363724031327084a743a787a3a37153717031 box27686_25_gram1739_run0_eq (box27686_25_gram1739_run32_eq)

def box27686_25_gram1739 : Tree 12 := .close 56 0x409884a798b696718761862186b996b898b661a59671a6218621762186b961a5819398739671a6217621974061a54031a62143a761a5a621984084a761a587a387938493a6536352a34198409740a273827352732173807376539143904363724031327084a743a787a3a37153717031
private theorem box27686_25_gram1739_checked : box27686_25_gram1739.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1737_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1739_run (by decide +kernel)

def box27686_25_gram1737 : Tree 12 := .split 7 0xa07376535371a34175a182a1a471 3 7 (61007627871623) box27686_25_gram1738 box27686_25_gram1739
private theorem box27686_25_gram1737_checked : box27686_25_gram1737.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1736_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1737_run box27686_25_gram1737_left_eq box27686_25_gram1737_right_eq box27686_25_gram1738_checked box27686_25_gram1739_checked

private def box27686_25_gram1740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1736_right.bind (run row27686Orientation.signs 22 0x32a076a2a051a3415031984084a743a787a3807350735371a341403143a7a67587a3a27387a175a1a471a341))).map Grid.toRows)
private def box27686_25_gram1740_run0 : Option (Grid 12) := box27686_25_gram1740_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1740_run0_eq : (box27686_25_gram1736_right.bind (run row27686Orientation.signs 22 0x32a076a2a051a3415031984084a743a787a3807350735371a341403143a7a67587a3a27387a175a1a471a341)) = box27686_25_gram1740_run0 := by decide +kernel

private theorem box27686_25_gram1740_run : box27686_25_gram1736_right.bind (run row27686Orientation.signs 22 0x32a076a2a051a3415031984084a743a787a3807350735371a341403143a7a67587a3a27387a175a1a471a341) = box27686_25_gram1740_run0 :=
  box27686_25_gram1740_run0_eq

private def box27686_25_gram1740_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1740_run0 0 0 3 7 (61007627871623) false).map Grid.toRows)
private def box27686_25_gram1740_left : Option (Grid 12) := box27686_25_gram1740_leftRows.map Grid.ofRows
private theorem box27686_25_gram1740_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1740_run0 0 0 3 7 (61007627871623) false = box27686_25_gram1740_left := by decide +kernel

private def box27686_25_gram1740_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1740_run0 0 0 3 7 (61007627871623) true).map Grid.toRows)
private def box27686_25_gram1740_right : Option (Grid 12) := box27686_25_gram1740_rightRows.map Grid.ofRows
private theorem box27686_25_gram1740_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1740_run0 0 0 3 7 (61007627871623) true = box27686_25_gram1740_right := by decide +kernel

private def box27686_25_gram1741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1740_left.bind (run row27686Orientation.signs 32 0x9762769196719761762196b898b661a59671a6218621762192a0974086b996a561a596a392a3819398738273914390439571a621a940974043a761a587a3a2732173a6537653914390436352a3414031327043a752736372537170313270))).map Grid.toRows)
private def box27686_25_gram1741_run0 : Option (Grid 12) := box27686_25_gram1741_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1741_run0_eq : (box27686_25_gram1740_left.bind (run row27686Orientation.signs 32 0x9762769196719761762196b898b661a59671a6218621762192a0974086b996a561a596a392a3819398738273914390439571a621a940974043a761a587a3a2732173a6537653914390436352a3414031327043a752736372537170313270)) = box27686_25_gram1741_run0 := by decide +kernel

private def box27686_25_gram1741_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1741_run0.bind (run row27686Orientation.signs 15 0x9762769196719761762196b898b661a59671a6218621762192a0974086b9))).map Grid.toRows)
private def box27686_25_gram1741_run32 : Option (Grid 12) := box27686_25_gram1741_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1741_run32_eq : (box27686_25_gram1741_run0.bind (run row27686Orientation.signs 15 0x9762769196719761762196b898b661a59671a6218621762192a0974086b9)) = box27686_25_gram1741_run32 := by decide +kernel

private theorem box27686_25_gram1741_run : box27686_25_gram1740_left.bind (run row27686Orientation.signs 47 0x9762769196719761762196b898b661a59671a6218621762192a0974086b996a561a596a392a3819398738273914390439571a621a940974043a761a587a3a2732173a6537653914390436352a3414031327043a752736372537170313270) = box27686_25_gram1741_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x9762769196719761762196b898b661a59671a6218621762192a0974086b996a561a596a392a3819398738273914390439571a621a940974043a761a587a3a2732173a6537653914390436352a3414031327043a752736372537170313270 box27686_25_gram1741_run0_eq (box27686_25_gram1741_run32_eq)

def box27686_25_gram1741 : Tree 12 := .close 47 0x9762769196719761762196b898b661a59671a6218621762192a0974086b996a561a596a392a3819398738273914390439571a621a940974043a761a587a3a2732173a6537653914390436352a3414031327043a752736372537170313270
private theorem box27686_25_gram1741_checked : box27686_25_gram1741.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1740_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1741_run (by decide +kernel)

private def box27686_25_gram1742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1740_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b961a59671a621762161a581939873a2738273a621974032a761a587a3a2732173a65376539143904363524031327043a75273637270313270))).map Grid.toRows)
private def box27686_25_gram1742_run0 : Option (Grid 12) := box27686_25_gram1742_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1742_run0_eq : (box27686_25_gram1740_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b961a59671a621762161a581939873a2738273a621974032a761a587a3a2732173a65376539143904363524031327043a75273637270313270)) = box27686_25_gram1742_run0 := by decide +kernel

private def box27686_25_gram1742_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1742_run0.bind (run row27686Orientation.signs 2 0x96b898b6))).map Grid.toRows)
private def box27686_25_gram1742_run32 : Option (Grid 12) := box27686_25_gram1742_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1742_run32_eq : (box27686_25_gram1742_run0.bind (run row27686Orientation.signs 2 0x96b898b6)) = box27686_25_gram1742_run32 := by decide +kernel

private theorem box27686_25_gram1742_run : box27686_25_gram1740_right.bind (run row27686Orientation.signs 34 0x96b898b696718621762186b961a59671a621762161a581939873a2738273a621974032a761a587a3a2732173a65376539143904363524031327043a75273637270313270) = box27686_25_gram1742_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x96b898b696718621762186b961a59671a621762161a581939873a2738273a621974032a761a587a3a2732173a65376539143904363524031327043a75273637270313270 box27686_25_gram1742_run0_eq (box27686_25_gram1742_run32_eq)

def box27686_25_gram1742 : Tree 12 := .close 34 0x96b898b696718621762186b961a59671a621762161a581939873a2738273a621974032a761a587a3a2732173a65376539143904363524031327043a75273637270313270
private theorem box27686_25_gram1742_checked : box27686_25_gram1742.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1740_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1742_run (by decide +kernel)

def box27686_25_gram1740 : Tree 12 := .split 22 0x32a076a2a051a3415031984084a743a787a3807350735371a341403143a7a67587a3a27387a175a1a471a341 3 7 (61007627871623) box27686_25_gram1741 box27686_25_gram1742
private theorem box27686_25_gram1740_checked : box27686_25_gram1740.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1736_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1740_run box27686_25_gram1740_left_eq box27686_25_gram1740_right_eq box27686_25_gram1741_checked box27686_25_gram1742_checked

def box27686_25_gram1736 : Tree 12 := .split 5 0x63723270637197417031 1 10 (151885685685651) box27686_25_gram1737 box27686_25_gram1740
private theorem box27686_25_gram1736_checked : box27686_25_gram1736.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1730_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1736_run box27686_25_gram1736_left_eq box27686_25_gram1736_right_eq box27686_25_gram1737_checked box27686_25_gram1740_checked

def box27686_25_gram1730 : Tree 12 := .split 4 0x9230914343713270 1 7 (-83839848594067) box27686_25_gram1731 box27686_25_gram1736
theorem box27686_25_gram1730_checked : box27686_25_gram1730.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1712_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1730_run box27686_25_gram1730_left_eq box27686_25_gram1730_right_eq box27686_25_gram1731_checked box27686_25_gram1736_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
