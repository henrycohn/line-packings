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
private def box27686_25_gram1640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1639_left.bind (run row27686Orientation.signs 3 0x87a3a3414371))).map Grid.toRows)
private def box27686_25_gram1640_run0 : Option (Grid 12) := box27686_25_gram1640_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1640_run0_eq : (box27686_25_gram1639_left.bind (run row27686Orientation.signs 3 0x87a3a3414371)) = box27686_25_gram1640_run0 := by decide +kernel

private theorem box27686_25_gram1640_run : box27686_25_gram1639_left.bind (run row27686Orientation.signs 3 0x87a3a3414371) = box27686_25_gram1640_run0 :=
  box27686_25_gram1640_run0_eq

private def box27686_25_gram1640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1640_run0 0 0 1 7 (-83839848594067) false).map Grid.toRows)
private def box27686_25_gram1640_left : Option (Grid 12) := box27686_25_gram1640_leftRows.map Grid.ofRows
private theorem box27686_25_gram1640_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1640_run0 0 0 1 7 (-83839848594067) false = box27686_25_gram1640_left := by decide +kernel

private def box27686_25_gram1640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1640_run0 0 0 1 7 (-83839848594067) true).map Grid.toRows)
private def box27686_25_gram1640_right : Option (Grid 12) := box27686_25_gram1640_rightRows.map Grid.ofRows
private theorem box27686_25_gram1640_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1640_run0 0 0 1 7 (-83839848594067) true = box27686_25_gram1640_right := by decide +kernel

private def box27686_25_gram1641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1640_left.bind (run row27686Orientation.signs 14 0x984084938471984084a787a3a3419731403180739143a47143717031))).map Grid.toRows)
private def box27686_25_gram1641_run0 : Option (Grid 12) := box27686_25_gram1641_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1641_run0_eq : (box27686_25_gram1640_left.bind (run row27686Orientation.signs 14 0x984084938471984084a787a3a3419731403180739143a47143717031)) = box27686_25_gram1641_run0 := by decide +kernel

private theorem box27686_25_gram1641_run : box27686_25_gram1640_left.bind (run row27686Orientation.signs 14 0x984084938471984084a787a3a3419731403180739143a47143717031) = box27686_25_gram1641_run0 :=
  box27686_25_gram1641_run0_eq

private def box27686_25_gram1641_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1641_run0 0 0 1 10 (151885685685651) false).map Grid.toRows)
private def box27686_25_gram1641_left : Option (Grid 12) := box27686_25_gram1641_leftRows.map Grid.ofRows
private theorem box27686_25_gram1641_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1641_run0 0 0 1 10 (151885685685651) false = box27686_25_gram1641_left := by decide +kernel

private def box27686_25_gram1641_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1641_run0 0 0 1 10 (151885685685651) true).map Grid.toRows)
private def box27686_25_gram1641_right : Option (Grid 12) := box27686_25_gram1641_rightRows.map Grid.ofRows
private theorem box27686_25_gram1641_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1641_run0 0 0 1 10 (151885685685651) true = box27686_25_gram1641_right := by decide +kernel

private def box27686_25_gram1642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1641_left.bind (run row27686Orientation.signs 3 0x75a1a471a341))).map Grid.toRows)
private def box27686_25_gram1642_run0 : Option (Grid 12) := box27686_25_gram1642_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1642_run0_eq : (box27686_25_gram1641_left.bind (run row27686Orientation.signs 3 0x75a1a471a341)) = box27686_25_gram1642_run0 := by decide +kernel

private theorem box27686_25_gram1642_run : box27686_25_gram1641_left.bind (run row27686Orientation.signs 3 0x75a1a471a341) = box27686_25_gram1642_run0 :=
  box27686_25_gram1642_run0_eq

private def box27686_25_gram1642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1642_run0 0 0 3 7 (25587726577939) false).map Grid.toRows)
private def box27686_25_gram1642_left : Option (Grid 12) := box27686_25_gram1642_leftRows.map Grid.ofRows
private theorem box27686_25_gram1642_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1642_run0 0 0 3 7 (25587726577939) false = box27686_25_gram1642_left := by decide +kernel

private def box27686_25_gram1642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1642_run0 0 0 3 7 (25587726577939) true).map Grid.toRows)
private def box27686_25_gram1642_right : Option (Grid 12) := box27686_25_gram1642_rightRows.map Grid.ofRows
private theorem box27686_25_gram1642_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1642_run0 0 0 3 7 (25587726577939) true = box27686_25_gram1642_right := by decide +kernel

private def box27686_25_gram1643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1642_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6967186217621632186b996b861a5987382739671a62186217621974086b961a590a387938193987382739671a621a9409740914061a590a376a2a621a94061a5a6536352a27352732173a0736372a3414031327087a39143537143717031))).map Grid.toRows)
private def box27686_25_gram1643_run0 : Option (Grid 12) := box27686_25_gram1643_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1643_run0_eq : (box27686_25_gram1642_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6967186217621632186b996b861a5987382739671a62186217621974086b961a590a387938193987382739671a621a9409740914061a590a376a2a621a94061a5a6536352a27352732173a0736372a3414031327087a39143537143717031)) = box27686_25_gram1643_run0 := by decide +kernel

private def box27686_25_gram1643_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1643_run0.bind (run row27686Orientation.signs 18 0x63b8b39898b6967186217621632186b996b861a5987382739671a62186217621974086b9))).map Grid.toRows)
private def box27686_25_gram1643_run32 : Option (Grid 12) := box27686_25_gram1643_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1643_run32_eq : (box27686_25_gram1643_run0.bind (run row27686Orientation.signs 18 0x63b8b39898b6967186217621632186b996b861a5987382739671a62186217621974086b9)) = box27686_25_gram1643_run32 := by decide +kernel

private theorem box27686_25_gram1643_run : box27686_25_gram1642_left.bind (run row27686Orientation.signs 50 0x63b8b39898b6967186217621632186b996b861a5987382739671a62186217621974086b961a590a387938193987382739671a621a9409740914061a590a376a2a621a94061a5a6536352a27352732173a0736372a3414031327087a39143537143717031) = box27686_25_gram1643_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x63b8b39898b6967186217621632186b996b861a5987382739671a62186217621974086b961a590a387938193987382739671a621a9409740914061a590a376a2a621a94061a5a6536352a27352732173a0736372a3414031327087a39143537143717031 box27686_25_gram1643_run0_eq (box27686_25_gram1643_run32_eq)

def box27686_25_gram1643 : Tree 12 := .close 50 0x63b8b39898b6967186217621632186b996b861a5987382739671a62186217621974086b961a590a387938193987382739671a621a9409740914061a590a376a2a621a94061a5a6536352a27352732173a0736372a3414031327087a39143537143717031
private theorem box27686_25_gram1643_checked : box27686_25_gram1643.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1642_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1643_run (by decide +kernel)

private def box27686_25_gram1644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1642_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696718621632186b961a58193987382739671a62176219740914061a590a376a2a62161a5a62161a5a6536352a27352732173637240313270a94087a3a0739143a371537143717031))).map Grid.toRows)
private def box27686_25_gram1644_run0 : Option (Grid 12) := box27686_25_gram1644_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1644_run0_eq : (box27686_25_gram1642_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696718621632186b961a58193987382739671a62176219740914061a590a376a2a62161a5a62161a5a6536352a27352732173637240313270a94087a3a0739143a371537143717031)) = box27686_25_gram1644_run0 := by decide +kernel

private def box27686_25_gram1644_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1644_run0.bind (run row27686Orientation.signs 8 0x63b996b8b39898b696718621632186b9))).map Grid.toRows)
private def box27686_25_gram1644_run32 : Option (Grid 12) := box27686_25_gram1644_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1644_run32_eq : (box27686_25_gram1644_run0.bind (run row27686Orientation.signs 8 0x63b996b8b39898b696718621632186b9)) = box27686_25_gram1644_run32 := by decide +kernel

private theorem box27686_25_gram1644_run : box27686_25_gram1642_right.bind (run row27686Orientation.signs 40 0x63b996b8b39898b696718621632186b961a58193987382739671a62176219740914061a590a376a2a62161a5a62161a5a6536352a27352732173637240313270a94087a3a0739143a371537143717031) = box27686_25_gram1644_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x63b996b8b39898b696718621632186b961a58193987382739671a62176219740914061a590a376a2a62161a5a62161a5a6536352a27352732173637240313270a94087a3a0739143a371537143717031 box27686_25_gram1644_run0_eq (box27686_25_gram1644_run32_eq)

def box27686_25_gram1644 : Tree 12 := .close 40 0x63b996b8b39898b696718621632186b961a58193987382739671a62176219740914061a590a376a2a62161a5a62161a5a6536352a27352732173637240313270a94087a3a0739143a371537143717031
private theorem box27686_25_gram1644_checked : box27686_25_gram1644.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1642_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1644_run (by decide +kernel)

def box27686_25_gram1642 : Tree 12 := .split 3 0x75a1a471a341 3 7 (25587726577939) box27686_25_gram1643 box27686_25_gram1644
private theorem box27686_25_gram1642_checked : box27686_25_gram1642.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1641_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1642_run box27686_25_gram1642_left_eq box27686_25_gram1642_right_eq box27686_25_gram1643_checked box27686_25_gram1644_checked

private def box27686_25_gram1645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1641_right.bind (run row27686Orientation.signs 6 0xa940a073a341a67575a1a471))).map Grid.toRows)
private def box27686_25_gram1645_run0 : Option (Grid 12) := box27686_25_gram1645_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1645_run0_eq : (box27686_25_gram1641_right.bind (run row27686Orientation.signs 6 0xa940a073a341a67575a1a471)) = box27686_25_gram1645_run0 := by decide +kernel

private theorem box27686_25_gram1645_run : box27686_25_gram1641_right.bind (run row27686Orientation.signs 6 0xa940a073a341a67575a1a471) = box27686_25_gram1645_run0 :=
  box27686_25_gram1645_run0_eq

private def box27686_25_gram1645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1645_run0 0 0 3 7 (25587726577939) false).map Grid.toRows)
private def box27686_25_gram1645_left : Option (Grid 12) := box27686_25_gram1645_leftRows.map Grid.ofRows
private theorem box27686_25_gram1645_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1645_run0 0 0 3 7 (25587726577939) false = box27686_25_gram1645_left := by decide +kernel

private def box27686_25_gram1645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1645_run0 0 0 3 7 (25587726577939) true).map Grid.toRows)
private def box27686_25_gram1645_right : Option (Grid 12) := box27686_25_gram1645_rightRows.map Grid.ofRows
private theorem box27686_25_gram1645_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1645_run0 0 0 3 7 (25587726577939) true = box27686_25_gram1645_right := by decide +kernel

private def box27686_25_gram1646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1645_left.bind (run row27686Orientation.signs 32 0x63b8b39898b69873967186217621632132a0974086b961a590a381939873a27382739671a62176219740914061a52173a65391437692967263525371403192a032a0a940974043a787a375a392a390a3a2735273a0735371a34140313270a94043a7a67575a390a3a0736372537170313270))).map Grid.toRows)
private def box27686_25_gram1646_run0 : Option (Grid 12) := box27686_25_gram1646_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1646_run0_eq : (box27686_25_gram1645_left.bind (run row27686Orientation.signs 32 0x63b8b39898b69873967186217621632132a0974086b961a590a381939873a27382739671a62176219740914061a52173a65391437692967263525371403192a032a0a940974043a787a375a392a390a3a2735273a0735371a34140313270a94043a7a67575a390a3a0736372537170313270)) = box27686_25_gram1646_run0 := by decide +kernel

private def box27686_25_gram1646_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1646_run0.bind (run row27686Orientation.signs 25 0x63b8b39898b69873967186217621632132a0974086b961a590a381939873a27382739671a62176219740914061a52173a653))).map Grid.toRows)
private def box27686_25_gram1646_run32 : Option (Grid 12) := box27686_25_gram1646_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1646_run32_eq : (box27686_25_gram1646_run0.bind (run row27686Orientation.signs 25 0x63b8b39898b69873967186217621632132a0974086b961a590a381939873a27382739671a62176219740914061a52173a653)) = box27686_25_gram1646_run32 := by decide +kernel

private theorem box27686_25_gram1646_run : box27686_25_gram1645_left.bind (run row27686Orientation.signs 57 0x63b8b39898b69873967186217621632132a0974086b961a590a381939873a27382739671a62176219740914061a52173a65391437692967263525371403192a032a0a940974043a787a375a392a390a3a2735273a0735371a34140313270a94043a7a67575a390a3a0736372537170313270) = box27686_25_gram1646_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x63b8b39898b69873967186217621632132a0974086b961a590a381939873a27382739671a62176219740914061a52173a65391437692967263525371403192a032a0a940974043a787a375a392a390a3a2735273a0735371a34140313270a94043a7a67575a390a3a0736372537170313270 box27686_25_gram1646_run0_eq (box27686_25_gram1646_run32_eq)

def box27686_25_gram1646 : Tree 12 := .close 57 0x63b8b39898b69873967186217621632132a0974086b961a590a381939873a27382739671a62176219740914061a52173a65391437692967263525371403192a032a0a940974043a787a375a392a390a3a2735273a0735371a34140313270a94043a7a67575a390a3a0736372537170313270
private theorem box27686_25_gram1646_checked : box27686_25_gram1646.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1645_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1646_run (by decide +kernel)

private def box27686_25_gram1647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1645_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621974086b961a596a390a3819398739671a621a9409740914061a590a38273a653914376926352a341403192a0a940974043a787a392a390a3a27352732173a07363723270637153717031))).map Grid.toRows)
private def box27686_25_gram1647_run0 : Option (Grid 12) := box27686_25_gram1647_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1647_run0_eq : (box27686_25_gram1645_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621974086b961a596a390a3819398739671a621a9409740914061a590a38273a653914376926352a341403192a0a940974043a787a392a390a3a27352732173a07363723270637153717031)) = box27686_25_gram1647_run0 := by decide +kernel

private def box27686_25_gram1647_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1647_run0.bind (run row27686Orientation.signs 11 0x86b996b898b6967186217621974086b961a596a390a3))).map Grid.toRows)
private def box27686_25_gram1647_run32 : Option (Grid 12) := box27686_25_gram1647_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1647_run32_eq : (box27686_25_gram1647_run0.bind (run row27686Orientation.signs 11 0x86b996b898b6967186217621974086b961a596a390a3)) = box27686_25_gram1647_run32 := by decide +kernel

private theorem box27686_25_gram1647_run : box27686_25_gram1645_right.bind (run row27686Orientation.signs 43 0x86b996b898b6967186217621974086b961a596a390a3819398739671a621a9409740914061a590a38273a653914376926352a341403192a0a940974043a787a392a390a3a27352732173a07363723270637153717031) = box27686_25_gram1647_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x86b996b898b6967186217621974086b961a596a390a3819398739671a621a9409740914061a590a38273a653914376926352a341403192a0a940974043a787a392a390a3a27352732173a07363723270637153717031 box27686_25_gram1647_run0_eq (box27686_25_gram1647_run32_eq)

def box27686_25_gram1647 : Tree 12 := .close 43 0x86b996b898b6967186217621974086b961a596a390a3819398739671a621a9409740914061a590a38273a653914376926352a341403192a0a940974043a787a392a390a3a27352732173a07363723270637153717031
private theorem box27686_25_gram1647_checked : box27686_25_gram1647.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1645_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1647_run (by decide +kernel)

def box27686_25_gram1645 : Tree 12 := .split 6 0xa940a073a341a67575a1a471 3 7 (25587726577939) box27686_25_gram1646 box27686_25_gram1647
private theorem box27686_25_gram1645_checked : box27686_25_gram1645.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1641_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1645_run box27686_25_gram1645_left_eq box27686_25_gram1645_right_eq box27686_25_gram1646_checked box27686_25_gram1647_checked

def box27686_25_gram1641 : Tree 12 := .split 14 0x984084938471984084a787a3a3419731403180739143a47143717031 1 10 (151885685685651) box27686_25_gram1642 box27686_25_gram1645
private theorem box27686_25_gram1641_checked : box27686_25_gram1641.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1640_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1641_run box27686_25_gram1641_left_eq box27686_25_gram1641_right_eq box27686_25_gram1642_checked box27686_25_gram1645_checked

private def box27686_25_gram1648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1640_right.bind (run row27686Orientation.signs 8 0x637253714031327075a1a47143717031))).map Grid.toRows)
private def box27686_25_gram1648_run0 : Option (Grid 12) := box27686_25_gram1648_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1648_run0_eq : (box27686_25_gram1640_right.bind (run row27686Orientation.signs 8 0x637253714031327075a1a47143717031)) = box27686_25_gram1648_run0 := by decide +kernel

private theorem box27686_25_gram1648_run : box27686_25_gram1640_right.bind (run row27686Orientation.signs 8 0x637253714031327075a1a47143717031) = box27686_25_gram1648_run0 :=
  box27686_25_gram1648_run0_eq

private def box27686_25_gram1648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1648_run0 0 0 1 10 (151885685685651) false).map Grid.toRows)
private def box27686_25_gram1648_left : Option (Grid 12) := box27686_25_gram1648_leftRows.map Grid.ofRows
private theorem box27686_25_gram1648_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1648_run0 0 0 1 10 (151885685685651) false = box27686_25_gram1648_left := by decide +kernel

private def box27686_25_gram1648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1648_run0 0 0 1 10 (151885685685651) true).map Grid.toRows)
private def box27686_25_gram1648_right : Option (Grid 12) := box27686_25_gram1648_rightRows.map Grid.ofRows
private theorem box27686_25_gram1648_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1648_run0 0 0 1 10 (151885685685651) true = box27686_25_gram1648_right := by decide +kernel

private def box27686_25_gram1649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1648_left.bind (run row27686Orientation.signs 11 0x8471a341a940984084a787a3a073807375a1a471a341))).map Grid.toRows)
private def box27686_25_gram1649_run0 : Option (Grid 12) := box27686_25_gram1649_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1649_run0_eq : (box27686_25_gram1648_left.bind (run row27686Orientation.signs 11 0x8471a341a940984084a787a3a073807375a1a471a341)) = box27686_25_gram1649_run0 := by decide +kernel

private theorem box27686_25_gram1649_run : box27686_25_gram1648_left.bind (run row27686Orientation.signs 11 0x8471a341a940984084a787a3a073807375a1a471a341) = box27686_25_gram1649_run0 :=
  box27686_25_gram1649_run0_eq

private def box27686_25_gram1649_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1649_run0 0 0 3 7 (25587726577939) false).map Grid.toRows)
private def box27686_25_gram1649_left : Option (Grid 12) := box27686_25_gram1649_leftRows.map Grid.ofRows
private theorem box27686_25_gram1649_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1649_run0 0 0 3 7 (25587726577939) false = box27686_25_gram1649_left := by decide +kernel

private def box27686_25_gram1649_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1649_run0 0 0 3 7 (25587726577939) true).map Grid.toRows)
private def box27686_25_gram1649_right : Option (Grid 12) := box27686_25_gram1649_rightRows.map Grid.ofRows
private theorem box27686_25_gram1649_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1649_run0 0 0 3 7 (25587726577939) true = box27686_25_gram1649_right := by decide +kernel

private def box27686_25_gram1650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1649_left.bind (run row27686Orientation.signs 32 0x976196b898b661a59671a6218621762186b961a59873817387a19671a62176219740914061a590a382739143769282a14031a62143a761a587a392a3a2732173a6536352a341973192a03270a9409840974090a384935273a073807391435371437170313270))).map Grid.toRows)
private def box27686_25_gram1650_run0 : Option (Grid 12) := box27686_25_gram1650_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1650_run0_eq : (box27686_25_gram1649_left.bind (run row27686Orientation.signs 32 0x976196b898b661a59671a6218621762186b961a59873817387a19671a62176219740914061a590a382739143769282a14031a62143a761a587a392a3a2732173a6536352a341973192a03270a9409840974090a384935273a073807391435371437170313270)) = box27686_25_gram1650_run0 := by decide +kernel

private def box27686_25_gram1650_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1650_run0.bind (run row27686Orientation.signs 19 0x976196b898b661a59671a6218621762186b961a59873817387a19671a62176219740914061a5))).map Grid.toRows)
private def box27686_25_gram1650_run32 : Option (Grid 12) := box27686_25_gram1650_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1650_run32_eq : (box27686_25_gram1650_run0.bind (run row27686Orientation.signs 19 0x976196b898b661a59671a6218621762186b961a59873817387a19671a62176219740914061a5)) = box27686_25_gram1650_run32 := by decide +kernel

private theorem box27686_25_gram1650_run : box27686_25_gram1649_left.bind (run row27686Orientation.signs 51 0x976196b898b661a59671a6218621762186b961a59873817387a19671a62176219740914061a590a382739143769282a14031a62143a761a587a392a3a2732173a6536352a341973192a03270a9409840974090a384935273a073807391435371437170313270) = box27686_25_gram1650_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x976196b898b661a59671a6218621762186b961a59873817387a19671a62176219740914061a590a382739143769282a14031a62143a761a587a392a3a2732173a6536352a341973192a03270a9409840974090a384935273a073807391435371437170313270 box27686_25_gram1650_run0_eq (box27686_25_gram1650_run32_eq)

def box27686_25_gram1650 : Tree 12 := .close 51 0x976196b898b661a59671a6218621762186b961a59873817387a19671a62176219740914061a590a382739143769282a14031a62143a761a587a392a3a2732173a6536352a341973192a03270a9409840974090a384935273a073807391435371437170313270
private theorem box27686_25_gram1650_checked : box27686_25_gram1650.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1649_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1650_run (by decide +kernel)

private def box27686_25_gram1651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1649_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a598738173873296718261a62186217621974086b961a590a398739671a6217621a9409740914061a590a3769282a19731a62192a0a94061a592a3a27382732173a6539143635240313270a940984043a787a384935273a0738073537170313270))).map Grid.toRows)
private def box27686_25_gram1651_run0 : Option (Grid 12) := box27686_25_gram1651_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1651_run0_eq : (box27686_25_gram1649_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a598738173873296718261a62186217621974086b961a590a398739671a6217621a9409740914061a590a3769282a19731a62192a0a94061a592a3a27382732173a6539143635240313270a940984043a787a384935273a0738073537170313270)) = box27686_25_gram1651_run0 := by decide +kernel

private def box27686_25_gram1651_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1651_run0.bind (run row27686Orientation.signs 21 0x862186b996b898b661a598738173873296718261a62186217621974086b961a590a398739671a6217621))).map Grid.toRows)
private def box27686_25_gram1651_run32 : Option (Grid 12) := box27686_25_gram1651_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1651_run32_eq : (box27686_25_gram1651_run0.bind (run row27686Orientation.signs 21 0x862186b996b898b661a598738173873296718261a62186217621974086b961a590a398739671a6217621)) = box27686_25_gram1651_run32 := by decide +kernel

private theorem box27686_25_gram1651_run : box27686_25_gram1649_right.bind (run row27686Orientation.signs 53 0x862186b996b898b661a598738173873296718261a62186217621974086b961a590a398739671a6217621a9409740914061a590a3769282a19731a62192a0a94061a592a3a27382732173a6539143635240313270a940984043a787a384935273a0738073537170313270) = box27686_25_gram1651_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x862186b996b898b661a598738173873296718261a62186217621974086b961a590a398739671a6217621a9409740914061a590a3769282a19731a62192a0a94061a592a3a27382732173a6539143635240313270a940984043a787a384935273a0738073537170313270 box27686_25_gram1651_run0_eq (box27686_25_gram1651_run32_eq)

def box27686_25_gram1651 : Tree 12 := .close 53 0x862186b996b898b661a598738173873296718261a62186217621974086b961a590a398739671a6217621a9409740914061a590a3769282a19731a62192a0a94061a592a3a27382732173a6539143635240313270a940984043a787a384935273a0738073537170313270
private theorem box27686_25_gram1651_checked : box27686_25_gram1651.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1649_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1651_run (by decide +kernel)

def box27686_25_gram1649 : Tree 12 := .split 11 0x8471a341a940984084a787a3a073807375a1a471a341 3 7 (25587726577939) box27686_25_gram1650 box27686_25_gram1651
private theorem box27686_25_gram1649_checked : box27686_25_gram1649.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1648_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1649_run box27686_25_gram1649_left_eq box27686_25_gram1649_right_eq box27686_25_gram1650_checked box27686_25_gram1651_checked

private def box27686_25_gram1652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1648_right.bind (run row27686Orientation.signs 32 0x869186b996b898b696718621762186b961a59671a621762161a597a39873a2738273217391437692a62192a032a0a94098409740914043a761a5a67597a387a381a390a3a2732173a0738073a65363525371a341403132a0a94084a743a7a2735273a07387a175a1a471a341))).map Grid.toRows)
private def box27686_25_gram1652_run0 : Option (Grid 12) := box27686_25_gram1652_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1652_run0_eq : (box27686_25_gram1648_right.bind (run row27686Orientation.signs 32 0x869186b996b898b696718621762186b961a59671a621762161a597a39873a2738273217391437692a62192a032a0a94098409740914043a761a5a67597a387a381a390a3a2732173a0738073a65363525371a341403132a0a94084a743a7a2735273a07387a175a1a471a341)) = box27686_25_gram1652_run0 := by decide +kernel

private def box27686_25_gram1652_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1652_run0.bind (run row27686Orientation.signs 22 0x869186b996b898b696718621762186b961a59671a621762161a597a39873a2738273217391437692a62192a0))).map Grid.toRows)
private def box27686_25_gram1652_run32 : Option (Grid 12) := box27686_25_gram1652_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1652_run32_eq : (box27686_25_gram1652_run0.bind (run row27686Orientation.signs 22 0x869186b996b898b696718621762186b961a59671a621762161a597a39873a2738273217391437692a62192a0)) = box27686_25_gram1652_run32 := by decide +kernel

private theorem box27686_25_gram1652_run : box27686_25_gram1648_right.bind (run row27686Orientation.signs 54 0x869186b996b898b696718621762186b961a59671a621762161a597a39873a2738273217391437692a62192a032a0a94098409740914043a761a5a67597a387a381a390a3a2732173a0738073a65363525371a341403132a0a94084a743a7a2735273a07387a175a1a471a341) = box27686_25_gram1652_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x869186b996b898b696718621762186b961a59671a621762161a597a39873a2738273217391437692a62192a032a0a94098409740914043a761a5a67597a387a381a390a3a2732173a0738073a65363525371a341403132a0a94084a743a7a2735273a07387a175a1a471a341 box27686_25_gram1652_run0_eq (box27686_25_gram1652_run32_eq)

def box27686_25_gram1652 : Tree 12 := .close 54 0x869186b996b898b696718621762186b961a59671a621762161a597a39873a2738273217391437692a62192a032a0a94098409740914043a761a5a67597a387a381a390a3a2732173a0738073a65363525371a341403132a0a94084a743a7a2735273a07387a175a1a471a341
private theorem box27686_25_gram1652_checked : box27686_25_gram1652.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1648_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1652_run (by decide +kernel)

def box27686_25_gram1648 : Tree 12 := .split 8 0x637253714031327075a1a47143717031 1 10 (151885685685651) box27686_25_gram1649 box27686_25_gram1652
private theorem box27686_25_gram1648_checked : box27686_25_gram1648.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1640_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1648_run box27686_25_gram1648_left_eq box27686_25_gram1648_right_eq box27686_25_gram1649_checked box27686_25_gram1652_checked

def box27686_25_gram1640 : Tree 12 := .split 3 0x87a3a3414371 1 7 (-83839848594067) box27686_25_gram1641 box27686_25_gram1648
theorem box27686_25_gram1640_checked : box27686_25_gram1640.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1639_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1640_run box27686_25_gram1640_left_eq box27686_25_gram1640_right_eq box27686_25_gram1641_checked box27686_25_gram1648_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
