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
private theorem box27686_25_gram1653_run : box27686_25_gram1639_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1639_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1639_right

private def box27686_25_gram1653_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1639_right 0 0 1 7 (-83839848594067) false).map Grid.toRows)
private def box27686_25_gram1653_left : Option (Grid 12) := box27686_25_gram1653_leftRows.map Grid.ofRows
private theorem box27686_25_gram1653_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1639_right 0 0 1 7 (-83839848594067) false = box27686_25_gram1653_left := by decide +kernel

private def box27686_25_gram1653_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1639_right 0 0 1 7 (-83839848594067) true).map Grid.toRows)
private def box27686_25_gram1653_right : Option (Grid 12) := box27686_25_gram1653_rightRows.map Grid.ofRows
private theorem box27686_25_gram1653_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1639_right 0 0 1 7 (-83839848594067) true = box27686_25_gram1653_right := by decide +kernel

private def box27686_25_gram1654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1653_left.bind (run row27686Orientation.signs 7 0x807387a3a3414031437197317031))).map Grid.toRows)
private def box27686_25_gram1654_run0 : Option (Grid 12) := box27686_25_gram1654_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1654_run0_eq : (box27686_25_gram1653_left.bind (run row27686Orientation.signs 7 0x807387a3a3414031437197317031)) = box27686_25_gram1654_run0 := by decide +kernel

private theorem box27686_25_gram1654_run : box27686_25_gram1653_left.bind (run row27686Orientation.signs 7 0x807387a3a3414031437197317031) = box27686_25_gram1654_run0 :=
  box27686_25_gram1654_run0_eq

private def box27686_25_gram1654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1654_run0 0 0 1 10 (151885685685651) false).map Grid.toRows)
private def box27686_25_gram1654_left : Option (Grid 12) := box27686_25_gram1654_leftRows.map Grid.ofRows
private theorem box27686_25_gram1654_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1654_run0 0 0 1 10 (151885685685651) false = box27686_25_gram1654_left := by decide +kernel

private def box27686_25_gram1654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1654_run0 0 0 1 10 (151885685685651) true).map Grid.toRows)
private def box27686_25_gram1654_right : Option (Grid 12) := box27686_25_gram1654_rightRows.map Grid.ofRows
private theorem box27686_25_gram1654_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1654_run0 0 0 1 10 (151885685685651) true = box27686_25_gram1654_right := by decide +kernel

private def box27686_25_gram1655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1654_left.bind (run row27686Orientation.signs 7 0x984084938471984084a775a1a471))).map Grid.toRows)
private def box27686_25_gram1655_run0 : Option (Grid 12) := box27686_25_gram1655_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1655_run0_eq : (box27686_25_gram1654_left.bind (run row27686Orientation.signs 7 0x984084938471984084a775a1a471)) = box27686_25_gram1655_run0 := by decide +kernel

private theorem box27686_25_gram1655_run : box27686_25_gram1654_left.bind (run row27686Orientation.signs 7 0x984084938471984084a775a1a471) = box27686_25_gram1655_run0 :=
  box27686_25_gram1655_run0_eq

private def box27686_25_gram1655_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1655_run0 0 0 3 7 (37394360342500) false).map Grid.toRows)
private def box27686_25_gram1655_left : Option (Grid 12) := box27686_25_gram1655_leftRows.map Grid.ofRows
private theorem box27686_25_gram1655_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1655_run0 0 0 3 7 (37394360342500) false = box27686_25_gram1655_left := by decide +kernel

private def box27686_25_gram1655_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1655_run0 0 0 3 7 (37394360342500) true).map Grid.toRows)
private def box27686_25_gram1655_right : Option (Grid 12) := box27686_25_gram1655_rightRows.map Grid.ofRows
private theorem box27686_25_gram1655_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1655_run0 0 0 3 7 (37394360342500) true = box27686_25_gram1655_right := by decide +kernel

private def box27686_25_gram1656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1655_left.bind (run row27686Orientation.signs 32 0x98b69671862186b996b861a59671a6218621762186b996a561a581939873827396719571a6219740914061a590a376a2a621a94061a590a3a6536352a94087a3a983a27352732173a0736372a341403132709143537143717031))).map Grid.toRows)
private def box27686_25_gram1656_run0 : Option (Grid 12) := box27686_25_gram1656_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1656_run0_eq : (box27686_25_gram1655_left.bind (run row27686Orientation.signs 32 0x98b69671862186b996b861a59671a6218621762186b996a561a581939873827396719571a6219740914061a590a376a2a621a94061a590a3a6536352a94087a3a983a27352732173a0736372a341403132709143537143717031)) = box27686_25_gram1656_run0 := by decide +kernel

private def box27686_25_gram1656_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1656_run0.bind (run row27686Orientation.signs 13 0x98b69671862186b996b861a59671a6218621762186b996a561a5))).map Grid.toRows)
private def box27686_25_gram1656_run32 : Option (Grid 12) := box27686_25_gram1656_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1656_run32_eq : (box27686_25_gram1656_run0.bind (run row27686Orientation.signs 13 0x98b69671862186b996b861a59671a6218621762186b996a561a5)) = box27686_25_gram1656_run32 := by decide +kernel

private theorem box27686_25_gram1656_run : box27686_25_gram1655_left.bind (run row27686Orientation.signs 45 0x98b69671862186b996b861a59671a6218621762186b996a561a581939873827396719571a6219740914061a590a376a2a621a94061a590a3a6536352a94087a3a983a27352732173a0736372a341403132709143537143717031) = box27686_25_gram1656_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x98b69671862186b996b861a59671a6218621762186b996a561a581939873827396719571a6219740914061a590a376a2a621a94061a590a3a6536352a94087a3a983a27352732173a0736372a341403132709143537143717031 box27686_25_gram1656_run0_eq (box27686_25_gram1656_run32_eq)

def box27686_25_gram1656 : Tree 12 := .close 45 0x98b69671862186b996b861a59671a6218621762186b996a561a581939873827396719571a6219740914061a590a376a2a621a94061a590a3a6536352a94087a3a983a27352732173a0736372a341403132709143537143717031
private theorem box27686_25_gram1656_checked : box27686_25_gram1656.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1655_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1656_run (by decide +kernel)

private def box27686_25_gram1657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1655_right.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a59671a6218621762186b996a561a5819398739573827396719571a6219740914061a590a3879376a2a621a940974061a5a653635287a3a983a27352732173a0736372a341403132709143537143717031))).map Grid.toRows)
private def box27686_25_gram1657_run0 : Option (Grid 12) := box27686_25_gram1657_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1657_run0_eq : (box27686_25_gram1655_right.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a59671a6218621762186b996a561a5819398739573827396719571a6219740914061a590a3879376a2a621a940974061a5a653635287a3a983a27352732173a0736372a341403132709143537143717031)) = box27686_25_gram1657_run0 := by decide +kernel

private def box27686_25_gram1657_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1657_run0.bind (run row27686Orientation.signs 14 0x8691862186b996b898b661a59671a6218621762186b996a561a58193))).map Grid.toRows)
private def box27686_25_gram1657_run32 : Option (Grid 12) := box27686_25_gram1657_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1657_run32_eq : (box27686_25_gram1657_run0.bind (run row27686Orientation.signs 14 0x8691862186b996b898b661a59671a6218621762186b996a561a58193)) = box27686_25_gram1657_run32 := by decide +kernel

private theorem box27686_25_gram1657_run : box27686_25_gram1655_right.bind (run row27686Orientation.signs 46 0x8691862186b996b898b661a59671a6218621762186b996a561a5819398739573827396719571a6219740914061a590a3879376a2a621a940974061a5a653635287a3a983a27352732173a0736372a341403132709143537143717031) = box27686_25_gram1657_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x8691862186b996b898b661a59671a6218621762186b996a561a5819398739573827396719571a6219740914061a590a3879376a2a621a940974061a5a653635287a3a983a27352732173a0736372a341403132709143537143717031 box27686_25_gram1657_run0_eq (box27686_25_gram1657_run32_eq)

def box27686_25_gram1657 : Tree 12 := .close 46 0x8691862186b996b898b661a59671a6218621762186b996a561a5819398739573827396719571a6219740914061a590a3879376a2a621a940974061a5a653635287a3a983a27352732173a0736372a341403132709143537143717031
private theorem box27686_25_gram1657_checked : box27686_25_gram1657.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1655_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1657_run (by decide +kernel)

def box27686_25_gram1655 : Tree 12 := .split 7 0x984084938471984084a775a1a471 3 7 (37394360342500) box27686_25_gram1656 box27686_25_gram1657
private theorem box27686_25_gram1655_checked : box27686_25_gram1655.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1654_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1655_run box27686_25_gram1655_left_eq box27686_25_gram1655_right_eq box27686_25_gram1656_checked box27686_25_gram1657_checked

private def box27686_25_gram1658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1654_right.bind (run row27686Orientation.signs 13 0xa0515371a3415041984084a743a7a67587a375a154a1a471a341))).map Grid.toRows)
private def box27686_25_gram1658_run0 : Option (Grid 12) := box27686_25_gram1658_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1658_run0_eq : (box27686_25_gram1654_right.bind (run row27686Orientation.signs 13 0xa0515371a3415041984084a743a7a67587a375a154a1a471a341)) = box27686_25_gram1658_run0 := by decide +kernel

private theorem box27686_25_gram1658_run : box27686_25_gram1654_right.bind (run row27686Orientation.signs 13 0xa0515371a3415041984084a743a7a67587a375a154a1a471a341) = box27686_25_gram1658_run0 :=
  box27686_25_gram1658_run0_eq

private def box27686_25_gram1658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1658_run0 0 0 3 7 (37394360342500) false).map Grid.toRows)
private def box27686_25_gram1658_left : Option (Grid 12) := box27686_25_gram1658_leftRows.map Grid.ofRows
private theorem box27686_25_gram1658_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1658_run0 0 0 3 7 (37394360342500) false = box27686_25_gram1658_left := by decide +kernel

private def box27686_25_gram1658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1658_run0 0 0 3 7 (37394360342500) true).map Grid.toRows)
private def box27686_25_gram1658_right : Option (Grid 12) := box27686_25_gram1658_rightRows.map Grid.ofRows
private theorem box27686_25_gram1658_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1658_run0 0 0 3 7 (37394360342500) true = box27686_25_gram1658_right := by decide +kernel

private def box27686_25_gram1659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1658_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762186b996a561a581939873827396719571a621a9409740914061a587a390a3a6539143769296726352a341403192a0a940974043a792a390a3a27352732173a07376a26372a34140313270a94043a7a273a0737031))).map Grid.toRows)
private def box27686_25_gram1659_run0 : Option (Grid 12) := box27686_25_gram1659_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1659_run0_eq : (box27686_25_gram1658_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762186b996a561a581939873827396719571a621a9409740914061a587a390a3a6539143769296726352a341403192a0a940974043a792a390a3a27352732173a07376a26372a34140313270a94043a7a273a0737031)) = box27686_25_gram1659_run0 := by decide +kernel

private def box27686_25_gram1659_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1659_run0.bind (run row27686Orientation.signs 16 0x86b996b898b696718621762186b996a561a581939873827396719571a621a940))).map Grid.toRows)
private def box27686_25_gram1659_run32 : Option (Grid 12) := box27686_25_gram1659_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1659_run32_eq : (box27686_25_gram1659_run0.bind (run row27686Orientation.signs 16 0x86b996b898b696718621762186b996a561a581939873827396719571a621a940)) = box27686_25_gram1659_run32 := by decide +kernel

private theorem box27686_25_gram1659_run : box27686_25_gram1658_left.bind (run row27686Orientation.signs 48 0x86b996b898b696718621762186b996a561a581939873827396719571a621a9409740914061a587a390a3a6539143769296726352a341403192a0a940974043a792a390a3a27352732173a07376a26372a34140313270a94043a7a273a0737031) = box27686_25_gram1659_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x86b996b898b696718621762186b996a561a581939873827396719571a621a9409740914061a587a390a3a6539143769296726352a341403192a0a940974043a792a390a3a27352732173a07376a26372a34140313270a94043a7a273a0737031 box27686_25_gram1659_run0_eq (box27686_25_gram1659_run32_eq)

def box27686_25_gram1659 : Tree 12 := .close 48 0x86b996b898b696718621762186b996a561a581939873827396719571a621a9409740914061a587a390a3a6539143769296726352a341403192a0a940974043a792a390a3a27352732173a07376a26372a34140313270a94043a7a273a0737031
private theorem box27686_25_gram1659_checked : box27686_25_gram1659.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1658_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1659_run (by decide +kernel)

private def box27686_25_gram1660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1658_right.bind (run row27686Orientation.signs 32 0x86b996b898b69873967186217621974061a587a381934031a621914086b943a761a596a390a39873a6539143769296726352a940974092a390a3a27382735273217376a26372a341403132a03270a94043a787a3a273a073637153717031))).map Grid.toRows)
private def box27686_25_gram1660_run0 : Option (Grid 12) := box27686_25_gram1660_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1660_run0_eq : (box27686_25_gram1658_right.bind (run row27686Orientation.signs 32 0x86b996b898b69873967186217621974061a587a381934031a621914086b943a761a596a390a39873a6539143769296726352a940974092a390a3a27382735273217376a26372a341403132a03270a94043a787a3a273a073637153717031)) = box27686_25_gram1660_run0 := by decide +kernel

private def box27686_25_gram1660_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1660_run0.bind (run row27686Orientation.signs 15 0x86b996b898b69873967186217621974061a587a381934031a621914086b9))).map Grid.toRows)
private def box27686_25_gram1660_run32 : Option (Grid 12) := box27686_25_gram1660_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1660_run32_eq : (box27686_25_gram1660_run0.bind (run row27686Orientation.signs 15 0x86b996b898b69873967186217621974061a587a381934031a621914086b9)) = box27686_25_gram1660_run32 := by decide +kernel

private theorem box27686_25_gram1660_run : box27686_25_gram1658_right.bind (run row27686Orientation.signs 47 0x86b996b898b69873967186217621974061a587a381934031a621914086b943a761a596a390a39873a6539143769296726352a940974092a390a3a27382735273217376a26372a341403132a03270a94043a787a3a273a073637153717031) = box27686_25_gram1660_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x86b996b898b69873967186217621974061a587a381934031a621914086b943a761a596a390a39873a6539143769296726352a940974092a390a3a27382735273217376a26372a341403132a03270a94043a787a3a273a073637153717031 box27686_25_gram1660_run0_eq (box27686_25_gram1660_run32_eq)

def box27686_25_gram1660 : Tree 12 := .close 47 0x86b996b898b69873967186217621974061a587a381934031a621914086b943a761a596a390a39873a6539143769296726352a940974092a390a3a27382735273217376a26372a341403132a03270a94043a787a3a273a073637153717031
private theorem box27686_25_gram1660_checked : box27686_25_gram1660.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1658_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1660_run (by decide +kernel)

def box27686_25_gram1658 : Tree 12 := .split 13 0xa0515371a3415041984084a743a7a67587a375a154a1a471a341 3 7 (37394360342500) box27686_25_gram1659 box27686_25_gram1660
private theorem box27686_25_gram1658_checked : box27686_25_gram1658.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1654_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1658_run box27686_25_gram1658_left_eq box27686_25_gram1658_right_eq box27686_25_gram1659_checked box27686_25_gram1660_checked

def box27686_25_gram1654 : Tree 12 := .split 7 0x807387a3a3414031437197317031 1 10 (151885685685651) box27686_25_gram1655 box27686_25_gram1658
private theorem box27686_25_gram1654_checked : box27686_25_gram1654.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1653_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1654_run box27686_25_gram1654_left_eq box27686_25_gram1654_right_eq box27686_25_gram1655_checked box27686_25_gram1658_checked

private def box27686_25_gram1661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1653_right.bind (run row27686Orientation.signs 5 0x63723270a37163717031))).map Grid.toRows)
private def box27686_25_gram1661_run0 : Option (Grid 12) := box27686_25_gram1661_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1661_run0_eq : (box27686_25_gram1653_right.bind (run row27686Orientation.signs 5 0x63723270a37163717031)) = box27686_25_gram1661_run0 := by decide +kernel

private theorem box27686_25_gram1661_run : box27686_25_gram1653_right.bind (run row27686Orientation.signs 5 0x63723270a37163717031) = box27686_25_gram1661_run0 :=
  box27686_25_gram1661_run0_eq

private def box27686_25_gram1661_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1661_run0 0 0 1 10 (151885685685651) false).map Grid.toRows)
private def box27686_25_gram1661_left : Option (Grid 12) := box27686_25_gram1661_leftRows.map Grid.ofRows
private theorem box27686_25_gram1661_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1661_run0 0 0 1 10 (151885685685651) false = box27686_25_gram1661_left := by decide +kernel

private def box27686_25_gram1661_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1661_run0 0 0 1 10 (151885685685651) true).map Grid.toRows)
private def box27686_25_gram1661_right : Option (Grid 12) := box27686_25_gram1661_rightRows.map Grid.ofRows
private theorem box27686_25_gram1661_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1661_run0 0 0 1 10 (151885685685651) true = box27686_25_gram1661_right := by decide +kernel

private def box27686_25_gram1662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1661_left.bind (run row27686Orientation.signs 10 0x984080738471403184a743a787a387a175a1a471))).map Grid.toRows)
private def box27686_25_gram1662_run0 : Option (Grid 12) := box27686_25_gram1662_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1662_run0_eq : (box27686_25_gram1661_left.bind (run row27686Orientation.signs 10 0x984080738471403184a743a787a387a175a1a471)) = box27686_25_gram1662_run0 := by decide +kernel

private theorem box27686_25_gram1662_run : box27686_25_gram1661_left.bind (run row27686Orientation.signs 10 0x984080738471403184a743a787a387a175a1a471) = box27686_25_gram1662_run0 :=
  box27686_25_gram1662_run0_eq

private def box27686_25_gram1662_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1662_run0 0 0 3 7 (37394360342500) false).map Grid.toRows)
private def box27686_25_gram1662_left : Option (Grid 12) := box27686_25_gram1662_leftRows.map Grid.ofRows
private theorem box27686_25_gram1662_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1662_run0 0 0 3 7 (37394360342500) false = box27686_25_gram1662_left := by decide +kernel

private def box27686_25_gram1662_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1662_run0 0 0 3 7 (37394360342500) true).map Grid.toRows)
private def box27686_25_gram1662_right : Option (Grid 12) := box27686_25_gram1662_rightRows.map Grid.ofRows
private theorem box27686_25_gram1662_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1662_run0 0 0 3 7 (37394360342500) true = box27686_25_gram1662_right := by decide +kernel

private def box27686_25_gram1663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1662_left.bind (run row27686Orientation.signs 32 0x976196b898b661a59671a6218621762186b961a58193987396719731a62176219740914061a58273914397314031a621984043a761a587a38493a27321738073a6537653635282a18471a341327087a35273217391435371437170313270))).map Grid.toRows)
private def box27686_25_gram1663_run0 : Option (Grid 12) := box27686_25_gram1663_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1663_run0_eq : (box27686_25_gram1662_left.bind (run row27686Orientation.signs 32 0x976196b898b661a59671a6218621762186b961a58193987396719731a62176219740914061a58273914397314031a621984043a761a587a38493a27321738073a6537653635282a18471a341327087a35273217391435371437170313270)) = box27686_25_gram1663_run0 := by decide +kernel

private def box27686_25_gram1663_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1663_run0.bind (run row27686Orientation.signs 15 0x976196b898b661a59671a6218621762186b961a58193987396719731a621))).map Grid.toRows)
private def box27686_25_gram1663_run32 : Option (Grid 12) := box27686_25_gram1663_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1663_run32_eq : (box27686_25_gram1663_run0.bind (run row27686Orientation.signs 15 0x976196b898b661a59671a6218621762186b961a58193987396719731a621)) = box27686_25_gram1663_run32 := by decide +kernel

private theorem box27686_25_gram1663_run : box27686_25_gram1662_left.bind (run row27686Orientation.signs 47 0x976196b898b661a59671a6218621762186b961a58193987396719731a62176219740914061a58273914397314031a621984043a761a587a38493a27321738073a6537653635282a18471a341327087a35273217391435371437170313270) = box27686_25_gram1663_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x976196b898b661a59671a6218621762186b961a58193987396719731a62176219740914061a58273914397314031a621984043a761a587a38493a27321738073a6537653635282a18471a341327087a35273217391435371437170313270 box27686_25_gram1663_run0_eq (box27686_25_gram1663_run32_eq)

def box27686_25_gram1663 : Tree 12 := .close 47 0x976196b898b661a59671a6218621762186b961a58193987396719731a62176219740914061a58273914397314031a621984043a761a587a38493a27321738073a6537653635282a18471a341327087a35273217391435371437170313270
private theorem box27686_25_gram1663_checked : box27686_25_gram1663.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1662_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1663_run (by decide +kernel)

private def box27686_25_gram1664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1662_right.bind (run row27686Orientation.signs 32 0x869186b996b898b661a596719731a621862176219740914086b961a5819398738273967197319031a62176219740914061a587a3914376a2a34197314031a62143a761a5a2732173a653635282a1a3413270984084935273217380739143a3715371437170313270))).map Grid.toRows)
private def box27686_25_gram1664_run0 : Option (Grid 12) := box27686_25_gram1664_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1664_run0_eq : (box27686_25_gram1662_right.bind (run row27686Orientation.signs 32 0x869186b996b898b661a596719731a621862176219740914086b961a5819398738273967197319031a62176219740914061a587a3914376a2a34197314031a62143a761a5a2732173a653635282a1a3413270984084935273217380739143a3715371437170313270)) = box27686_25_gram1664_run0 := by decide +kernel

private def box27686_25_gram1664_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1664_run0.bind (run row27686Orientation.signs 20 0x869186b996b898b661a596719731a621862176219740914086b961a5819398738273967197319031))).map Grid.toRows)
private def box27686_25_gram1664_run32 : Option (Grid 12) := box27686_25_gram1664_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1664_run32_eq : (box27686_25_gram1664_run0.bind (run row27686Orientation.signs 20 0x869186b996b898b661a596719731a621862176219740914086b961a5819398738273967197319031)) = box27686_25_gram1664_run32 := by decide +kernel

private theorem box27686_25_gram1664_run : box27686_25_gram1662_right.bind (run row27686Orientation.signs 52 0x869186b996b898b661a596719731a621862176219740914086b961a5819398738273967197319031a62176219740914061a587a3914376a2a34197314031a62143a761a5a2732173a653635282a1a3413270984084935273217380739143a3715371437170313270) = box27686_25_gram1664_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x869186b996b898b661a596719731a621862176219740914086b961a5819398738273967197319031a62176219740914061a587a3914376a2a34197314031a62143a761a5a2732173a653635282a1a3413270984084935273217380739143a3715371437170313270 box27686_25_gram1664_run0_eq (box27686_25_gram1664_run32_eq)

def box27686_25_gram1664 : Tree 12 := .close 52 0x869186b996b898b661a596719731a621862176219740914086b961a5819398738273967197319031a62176219740914061a587a3914376a2a34197314031a62143a761a5a2732173a653635282a1a3413270984084935273217380739143a3715371437170313270
private theorem box27686_25_gram1664_checked : box27686_25_gram1664.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1662_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1664_run (by decide +kernel)

def box27686_25_gram1662 : Tree 12 := .split 10 0x984080738471403184a743a787a387a175a1a471 3 7 (37394360342500) box27686_25_gram1663 box27686_25_gram1664
private theorem box27686_25_gram1662_checked : box27686_25_gram1662.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1661_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1662_run box27686_25_gram1662_left_eq box27686_25_gram1662_right_eq box27686_25_gram1663_checked box27686_25_gram1664_checked

private def box27686_25_gram1665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1661_right.bind (run row27686Orientation.signs 28 0x92a3a273a3414031a940914043a797a3a051a3415031a940984084a743a75273a073807387a15371a341403143a7a67587a3507375a1a471))).map Grid.toRows)
private def box27686_25_gram1665_run0 : Option (Grid 12) := box27686_25_gram1665_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1665_run0_eq : (box27686_25_gram1661_right.bind (run row27686Orientation.signs 28 0x92a3a273a3414031a940914043a797a3a051a3415031a940984084a743a75273a073807387a15371a341403143a7a67587a3507375a1a471)) = box27686_25_gram1665_run0 := by decide +kernel

private theorem box27686_25_gram1665_run : box27686_25_gram1661_right.bind (run row27686Orientation.signs 28 0x92a3a273a3414031a940914043a797a3a051a3415031a940984084a743a75273a073807387a15371a341403143a7a67587a3507375a1a471) = box27686_25_gram1665_run0 :=
  box27686_25_gram1665_run0_eq

private def box27686_25_gram1665_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1665_run0 0 0 3 7 (37394360342500) false).map Grid.toRows)
private def box27686_25_gram1665_left : Option (Grid 12) := box27686_25_gram1665_leftRows.map Grid.ofRows
private theorem box27686_25_gram1665_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1665_run0 0 0 3 7 (37394360342500) false = box27686_25_gram1665_left := by decide +kernel

private def box27686_25_gram1665_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1665_run0 0 0 3 7 (37394360342500) true).map Grid.toRows)
private def box27686_25_gram1665_right : Option (Grid 12) := box27686_25_gram1665_rightRows.map Grid.ofRows
private theorem box27686_25_gram1665_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1665_run0 0 0 3 7 (37394360342500) true = box27686_25_gram1665_right := by decide +kernel

private def box27686_25_gram1666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1665_left.bind (run row27686Orientation.signs 32 0x76939673769263727691967132a09740914096b898b661a59873a273a07391439671a34197314031a621862176219740914086b943a761a587a396a392a390a381939873a273827321739143769263529671a3414031a62192a03270a9409740914043a761a587a390a3a27352732173a073a6539143769263525371973170313270))).map Grid.toRows)
private def box27686_25_gram1666_run0 : Option (Grid 12) := box27686_25_gram1666_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1666_run0_eq : (box27686_25_gram1665_left.bind (run row27686Orientation.signs 32 0x76939673769263727691967132a09740914096b898b661a59873a273a07391439671a34197314031a621862176219740914086b943a761a587a396a392a390a381939873a273827321739143769263529671a3414031a62192a03270a9409740914043a761a587a390a3a27352732173a073a6539143769263525371973170313270)) = box27686_25_gram1666_run0 := by decide +kernel

private def box27686_25_gram1666_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1666_run0.bind (run row27686Orientation.signs 32 0x76939673769263727691967132a09740914096b898b661a59873a273a07391439671a34197314031a621862176219740914086b943a761a587a396a392a390a38193))).map Grid.toRows)
private def box27686_25_gram1666_run32 : Option (Grid 12) := box27686_25_gram1666_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1666_run32_eq : (box27686_25_gram1666_run0.bind (run row27686Orientation.signs 32 0x76939673769263727691967132a09740914096b898b661a59873a273a07391439671a34197314031a621862176219740914086b943a761a587a396a392a390a38193)) = box27686_25_gram1666_run32 := by decide +kernel

private def box27686_25_gram1666_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1666_run32.bind (run row27686Orientation.signs 1 0x7693))).map Grid.toRows)
private def box27686_25_gram1666_run64 : Option (Grid 12) := box27686_25_gram1666_run64Rows.map Grid.ofRows
private theorem box27686_25_gram1666_run64_eq : (box27686_25_gram1666_run32.bind (run row27686Orientation.signs 1 0x7693)) = box27686_25_gram1666_run64 := by decide +kernel

private theorem box27686_25_gram1666_run : box27686_25_gram1665_left.bind (run row27686Orientation.signs 65 0x76939673769263727691967132a09740914096b898b661a59873a273a07391439671a34197314031a621862176219740914086b943a761a587a396a392a390a381939873a273827321739143769263529671a3414031a62192a03270a9409740914043a761a587a390a3a27352732173a073a6539143769263525371973170313270) = box27686_25_gram1666_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x76939673769263727691967132a09740914096b898b661a59873a273a07391439671a34197314031a621862176219740914086b943a761a587a396a392a390a381939873a273827321739143769263529671a3414031a62192a03270a9409740914043a761a587a390a3a27352732173a073a6539143769263525371973170313270 box27686_25_gram1666_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x76939673769263727691967132a09740914096b898b661a59873a273a07391439671a34197314031a621862176219740914086b943a761a587a396a392a390a38193 box27686_25_gram1666_run32_eq (box27686_25_gram1666_run64_eq))

def box27686_25_gram1666 : Tree 12 := .close 65 0x76939673769263727691967132a09740914096b898b661a59873a273a07391439671a34197314031a621862176219740914086b943a761a587a396a392a390a381939873a273827321739143769263529671a3414031a62192a03270a9409740914043a761a587a390a3a27352732173a073a6539143769263525371973170313270
private theorem box27686_25_gram1666_checked : box27686_25_gram1666.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1665_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1666_run (by decide +kernel)

private def box27686_25_gram1667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1665_right.bind (run row27686Orientation.signs 32 0x98b69873967197318621762186b961a587a38193987382739671a341a62176219740914061a587a3a27321739143904376924031a62192a0327043a761a5a2732173a073a6536352537170313270))).map Grid.toRows)
private def box27686_25_gram1667_run0 : Option (Grid 12) := box27686_25_gram1667_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1667_run0_eq : (box27686_25_gram1665_right.bind (run row27686Orientation.signs 32 0x98b69873967197318621762186b961a587a38193987382739671a341a62176219740914061a587a3a27321739143904376924031a62192a0327043a761a5a2732173a073a6536352537170313270)) = box27686_25_gram1667_run0 := by decide +kernel

private def box27686_25_gram1667_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1667_run0.bind (run row27686Orientation.signs 7 0x98b69873967197318621762186b9))).map Grid.toRows)
private def box27686_25_gram1667_run32 : Option (Grid 12) := box27686_25_gram1667_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1667_run32_eq : (box27686_25_gram1667_run0.bind (run row27686Orientation.signs 7 0x98b69873967197318621762186b9)) = box27686_25_gram1667_run32 := by decide +kernel

private theorem box27686_25_gram1667_run : box27686_25_gram1665_right.bind (run row27686Orientation.signs 39 0x98b69873967197318621762186b961a587a38193987382739671a341a62176219740914061a587a3a27321739143904376924031a62192a0327043a761a5a2732173a073a6536352537170313270) = box27686_25_gram1667_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x98b69873967197318621762186b961a587a38193987382739671a341a62176219740914061a587a3a27321739143904376924031a62192a0327043a761a5a2732173a073a6536352537170313270 box27686_25_gram1667_run0_eq (box27686_25_gram1667_run32_eq)

def box27686_25_gram1667 : Tree 12 := .close 39 0x98b69873967197318621762186b961a587a38193987382739671a341a62176219740914061a587a3a27321739143904376924031a62192a0327043a761a5a2732173a073a6536352537170313270
private theorem box27686_25_gram1667_checked : box27686_25_gram1667.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1665_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1667_run (by decide +kernel)

def box27686_25_gram1665 : Tree 12 := .split 28 0x92a3a273a3414031a940914043a797a3a051a3415031a940984084a743a75273a073807387a15371a341403143a7a67587a3507375a1a471 3 7 (37394360342500) box27686_25_gram1666 box27686_25_gram1667
private theorem box27686_25_gram1665_checked : box27686_25_gram1665.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1661_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1665_run box27686_25_gram1665_left_eq box27686_25_gram1665_right_eq box27686_25_gram1666_checked box27686_25_gram1667_checked

def box27686_25_gram1661 : Tree 12 := .split 5 0x63723270a37163717031 1 10 (151885685685651) box27686_25_gram1662 box27686_25_gram1665
private theorem box27686_25_gram1661_checked : box27686_25_gram1661.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1653_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1661_run box27686_25_gram1661_left_eq box27686_25_gram1661_right_eq box27686_25_gram1662_checked box27686_25_gram1665_checked

def box27686_25_gram1653 : Tree 12 := .split 0 0x0 1 7 (-83839848594067) box27686_25_gram1654 box27686_25_gram1661
theorem box27686_25_gram1653_checked : box27686_25_gram1653.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1639_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1653_run box27686_25_gram1653_left_eq box27686_25_gram1653_right_eq box27686_25_gram1654_checked box27686_25_gram1661_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
