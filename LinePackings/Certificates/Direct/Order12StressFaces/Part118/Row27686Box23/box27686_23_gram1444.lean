module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_23_gram1444_run : box27686_23_gram1443_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1443_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1443_left

private def box27686_23_gram1444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1443_left 0 0 1 7 (-82972851789727) false).map Grid.toRows)
private def box27686_23_gram1444_left : Option (Grid 12) := box27686_23_gram1444_leftRows.map Grid.ofRows
private theorem box27686_23_gram1444_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1443_left 0 0 1 7 (-82972851789727) false = box27686_23_gram1444_left := by decide +kernel

private def box27686_23_gram1444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1443_left 0 0 1 7 (-82972851789727) true).map Grid.toRows)
private def box27686_23_gram1444_right : Option (Grid 12) := box27686_23_gram1444_rightRows.map Grid.ofRows
private theorem box27686_23_gram1444_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1443_left 0 0 1 7 (-82972851789727) true = box27686_23_gram1444_right := by decide +kernel

private def box27686_23_gram1445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1444_left.bind (run row27686Orientation.signs 15 0x9840849398408073847184a787a3a341973140319143a471637143717031))).map Grid.toRows)
private def box27686_23_gram1445_run0 : Option (Grid 12) := box27686_23_gram1445_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1445_run0_eq : (box27686_23_gram1444_left.bind (run row27686Orientation.signs 15 0x9840849398408073847184a787a3a341973140319143a471637143717031)) = box27686_23_gram1445_run0 := by decide +kernel

private theorem box27686_23_gram1445_run : box27686_23_gram1444_left.bind (run row27686Orientation.signs 15 0x9840849398408073847184a787a3a341973140319143a471637143717031) = box27686_23_gram1445_run0 :=
  box27686_23_gram1445_run0_eq

private def box27686_23_gram1445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1445_run0 0 0 1 10 (151290085734442) false).map Grid.toRows)
private def box27686_23_gram1445_left : Option (Grid 12) := box27686_23_gram1445_leftRows.map Grid.ofRows
private theorem box27686_23_gram1445_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1445_run0 0 0 1 10 (151290085734442) false = box27686_23_gram1445_left := by decide +kernel

private def box27686_23_gram1445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1445_run0 0 0 1 10 (151290085734442) true).map Grid.toRows)
private def box27686_23_gram1445_right : Option (Grid 12) := box27686_23_gram1445_rightRows.map Grid.ofRows
private theorem box27686_23_gram1445_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1445_run0 0 0 1 10 (151290085734442) true = box27686_23_gram1445_right := by decide +kernel

private def box27686_23_gram1446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1445_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_23_gram1446_run0 : Option (Grid 12) := box27686_23_gram1446_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1446_run0_eq : (box27686_23_gram1445_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_23_gram1446_run0 := by decide +kernel

private theorem box27686_23_gram1446_run : box27686_23_gram1445_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_23_gram1446_run0 :=
  box27686_23_gram1446_run0_eq

private def box27686_23_gram1446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1446_run0 0 0 3 7 (24760380722336) false).map Grid.toRows)
private def box27686_23_gram1446_left : Option (Grid 12) := box27686_23_gram1446_leftRows.map Grid.ofRows
private theorem box27686_23_gram1446_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1446_run0 0 0 3 7 (24760380722336) false = box27686_23_gram1446_left := by decide +kernel

private def box27686_23_gram1446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1446_run0 0 0 3 7 (24760380722336) true).map Grid.toRows)
private def box27686_23_gram1446_right : Option (Grid 12) := box27686_23_gram1446_rightRows.map Grid.ofRows
private theorem box27686_23_gram1446_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1446_run0 0 0 3 7 (24760380722336) true = box27686_23_gram1446_right := by decide +kernel

private def box27686_23_gram1447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1446_left.bind (run row27686Orientation.signs 32 0x63b8b39898b69873967186217621632186b996b861a59671a621862176219740914061a590a398738273817376a2a62161a58793a6536352a940974087a3a27352732173a0736372a34140313270a371537143717031))).map Grid.toRows)
private def box27686_23_gram1447_run0 : Option (Grid 12) := box27686_23_gram1447_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1447_run0_eq : (box27686_23_gram1446_left.bind (run row27686Orientation.signs 32 0x63b8b39898b69873967186217621632186b996b861a59671a621862176219740914061a590a398738273817376a2a62161a58793a6536352a940974087a3a27352732173a0736372a34140313270a371537143717031)) = box27686_23_gram1447_run0 := by decide +kernel

private def box27686_23_gram1447_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1447_run0.bind (run row27686Orientation.signs 11 0x63b8b39898b69873967186217621632186b996b861a5))).map Grid.toRows)
private def box27686_23_gram1447_run32 : Option (Grid 12) := box27686_23_gram1447_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1447_run32_eq : (box27686_23_gram1447_run0.bind (run row27686Orientation.signs 11 0x63b8b39898b69873967186217621632186b996b861a5)) = box27686_23_gram1447_run32 := by decide +kernel

private theorem box27686_23_gram1447_run : box27686_23_gram1446_left.bind (run row27686Orientation.signs 43 0x63b8b39898b69873967186217621632186b996b861a59671a621862176219740914061a590a398738273817376a2a62161a58793a6536352a940974087a3a27352732173a0736372a34140313270a371537143717031) = box27686_23_gram1447_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x63b8b39898b69873967186217621632186b996b861a59671a621862176219740914061a590a398738273817376a2a62161a58793a6536352a940974087a3a27352732173a0736372a34140313270a371537143717031 box27686_23_gram1447_run0_eq (box27686_23_gram1447_run32_eq)

def box27686_23_gram1447 : Tree 12 := .close 43 0x63b8b39898b69873967186217621632186b996b861a59671a621862176219740914061a590a398738273817376a2a62161a58793a6536352a940974087a3a27352732173a0736372a34140313270a371537143717031
private theorem box27686_23_gram1447_checked : box27686_23_gram1447.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1446_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1447_run (by decide +kernel)

private def box27686_23_gram1448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1446_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b996b861a59671a6218621974061a581939873827376a2a621914061a590a38793a6536352a940974087a390a3a983a27352732173a0736372a34140313270a940a0739143a371537143717031))).map Grid.toRows)
private def box27686_23_gram1448_run0 : Option (Grid 12) := box27686_23_gram1448_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1448_run0_eq : (box27686_23_gram1446_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b996b861a59671a6218621974061a581939873827376a2a621914061a590a38793a6536352a940974087a390a3a983a27352732173a0736372a34140313270a940a0739143a371537143717031)) = box27686_23_gram1448_run0 := by decide +kernel

private def box27686_23_gram1448_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1448_run0.bind (run row27686Orientation.signs 12 0x96b898b696718621762186b996b861a59671a62186219740))).map Grid.toRows)
private def box27686_23_gram1448_run32 : Option (Grid 12) := box27686_23_gram1448_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1448_run32_eq : (box27686_23_gram1448_run0.bind (run row27686Orientation.signs 12 0x96b898b696718621762186b996b861a59671a62186219740)) = box27686_23_gram1448_run32 := by decide +kernel

private theorem box27686_23_gram1448_run : box27686_23_gram1446_right.bind (run row27686Orientation.signs 44 0x96b898b696718621762186b996b861a59671a6218621974061a581939873827376a2a621914061a590a38793a6536352a940974087a390a3a983a27352732173a0736372a34140313270a940a0739143a371537143717031) = box27686_23_gram1448_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x96b898b696718621762186b996b861a59671a6218621974061a581939873827376a2a621914061a590a38793a6536352a940974087a390a3a983a27352732173a0736372a34140313270a940a0739143a371537143717031 box27686_23_gram1448_run0_eq (box27686_23_gram1448_run32_eq)

def box27686_23_gram1448 : Tree 12 := .close 44 0x96b898b696718621762186b996b861a59671a6218621974061a581939873827376a2a621914061a590a38793a6536352a940974087a390a3a983a27352732173a0736372a34140313270a940a0739143a371537143717031
private theorem box27686_23_gram1448_checked : box27686_23_gram1448.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1446_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1448_run (by decide +kernel)

def box27686_23_gram1446 : Tree 12 := .split 2 0x75a1a471 3 7 (24760380722336) box27686_23_gram1447 box27686_23_gram1448
private theorem box27686_23_gram1446_checked : box27686_23_gram1446.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1445_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1446_run box27686_23_gram1446_left_eq box27686_23_gram1446_right_eq box27686_23_gram1447_checked box27686_23_gram1448_checked

private def box27686_23_gram1449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1445_right.bind (run row27686Orientation.signs 7 0xa341a940a675a07375a1a471a341))).map Grid.toRows)
private def box27686_23_gram1449_run0 : Option (Grid 12) := box27686_23_gram1449_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1449_run0_eq : (box27686_23_gram1445_right.bind (run row27686Orientation.signs 7 0xa341a940a675a07375a1a471a341)) = box27686_23_gram1449_run0 := by decide +kernel

private theorem box27686_23_gram1449_run : box27686_23_gram1445_right.bind (run row27686Orientation.signs 7 0xa341a940a675a07375a1a471a341) = box27686_23_gram1449_run0 :=
  box27686_23_gram1449_run0_eq

private def box27686_23_gram1449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1449_run0 0 0 3 7 (24760380722336) false).map Grid.toRows)
private def box27686_23_gram1449_left : Option (Grid 12) := box27686_23_gram1449_leftRows.map Grid.ofRows
private theorem box27686_23_gram1449_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1449_run0 0 0 3 7 (24760380722336) false = box27686_23_gram1449_left := by decide +kernel

private def box27686_23_gram1449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1449_run0 0 0 3 7 (24760380722336) true).map Grid.toRows)
private def box27686_23_gram1449_right : Option (Grid 12) := box27686_23_gram1449_rightRows.map Grid.ofRows
private theorem box27686_23_gram1449_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1449_run0 0 0 3 7 (24760380722336) true = box27686_23_gram1449_right := by decide +kernel

private def box27686_23_gram1450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1449_left.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b961a596a398739671a621a9409740914061a590a3a27382732173a653914376926352a341403192a03270a940974043a787a392a390a3a2735273a0736372537170313270))).map Grid.toRows)
private def box27686_23_gram1450_run0 : Option (Grid 12) := box27686_23_gram1450_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1450_run0_eq : (box27686_23_gram1449_left.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b961a596a398739671a621a9409740914061a590a3a27382732173a653914376926352a341403192a03270a940974043a787a392a390a3a2735273a0736372537170313270)) = box27686_23_gram1450_run0 := by decide +kernel

private def box27686_23_gram1450_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1450_run0.bind (run row27686Orientation.signs 8 0x96b898b696718621762186b961a596a3))).map Grid.toRows)
private def box27686_23_gram1450_run32 : Option (Grid 12) := box27686_23_gram1450_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1450_run32_eq : (box27686_23_gram1450_run0.bind (run row27686Orientation.signs 8 0x96b898b696718621762186b961a596a3)) = box27686_23_gram1450_run32 := by decide +kernel

private theorem box27686_23_gram1450_run : box27686_23_gram1449_left.bind (run row27686Orientation.signs 40 0x96b898b696718621762186b961a596a398739671a621a9409740914061a590a3a27382732173a653914376926352a341403192a03270a940974043a787a392a390a3a2735273a0736372537170313270) = box27686_23_gram1450_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x96b898b696718621762186b961a596a398739671a621a9409740914061a590a3a27382732173a653914376926352a341403192a03270a940974043a787a392a390a3a2735273a0736372537170313270 box27686_23_gram1450_run0_eq (box27686_23_gram1450_run32_eq)

def box27686_23_gram1450 : Tree 12 := .close 40 0x96b898b696718621762186b961a596a398739671a621a9409740914061a590a3a27382732173a653914376926352a341403192a03270a940974043a787a392a390a3a2735273a0736372537170313270
private theorem box27686_23_gram1450_checked : box27686_23_gram1450.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1449_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1450_run (by decide +kernel)

private def box27686_23_gram1451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1449_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a59671a62186217621974061a590a3819398737692a621a9409740914061a592a390a3a27382732173a073a65391436352403192a0327043a787a352736372537170313270))).map Grid.toRows)
private def box27686_23_gram1451_run0 : Option (Grid 12) := box27686_23_gram1451_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1451_run0_eq : (box27686_23_gram1449_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a59671a62186217621974061a590a3819398737692a621a9409740914061a592a390a3a27382732173a073a65391436352403192a0327043a787a352736372537170313270)) = box27686_23_gram1451_run0 := by decide +kernel

private def box27686_23_gram1451_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1451_run0.bind (run row27686Orientation.signs 7 0x862186b996b898b661a59671a621))).map Grid.toRows)
private def box27686_23_gram1451_run32 : Option (Grid 12) := box27686_23_gram1451_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1451_run32_eq : (box27686_23_gram1451_run0.bind (run row27686Orientation.signs 7 0x862186b996b898b661a59671a621)) = box27686_23_gram1451_run32 := by decide +kernel

private theorem box27686_23_gram1451_run : box27686_23_gram1449_right.bind (run row27686Orientation.signs 39 0x862186b996b898b661a59671a62186217621974061a590a3819398737692a621a9409740914061a592a390a3a27382732173a073a65391436352403192a0327043a787a352736372537170313270) = box27686_23_gram1451_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x862186b996b898b661a59671a62186217621974061a590a3819398737692a621a9409740914061a592a390a3a27382732173a073a65391436352403192a0327043a787a352736372537170313270 box27686_23_gram1451_run0_eq (box27686_23_gram1451_run32_eq)

def box27686_23_gram1451 : Tree 12 := .close 39 0x862186b996b898b661a59671a62186217621974061a590a3819398737692a621a9409740914061a592a390a3a27382732173a073a65391436352403192a0327043a787a352736372537170313270
private theorem box27686_23_gram1451_checked : box27686_23_gram1451.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1449_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1451_run (by decide +kernel)

def box27686_23_gram1449 : Tree 12 := .split 7 0xa341a940a675a07375a1a471a341 3 7 (24760380722336) box27686_23_gram1450 box27686_23_gram1451
private theorem box27686_23_gram1449_checked : box27686_23_gram1449.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1445_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1449_run box27686_23_gram1449_left_eq box27686_23_gram1449_right_eq box27686_23_gram1450_checked box27686_23_gram1451_checked

def box27686_23_gram1445 : Tree 12 := .split 15 0x9840849398408073847184a787a3a341973140319143a471637143717031 1 10 (151290085734442) box27686_23_gram1446 box27686_23_gram1449
private theorem box27686_23_gram1445_checked : box27686_23_gram1445.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1444_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1445_run box27686_23_gram1445_left_eq box27686_23_gram1445_right_eq box27686_23_gram1446_checked box27686_23_gram1449_checked

private def box27686_23_gram1452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1444_right.bind (run row27686Orientation.signs 12 0x5031507363725371973140313270914375a1a47143717031))).map Grid.toRows)
private def box27686_23_gram1452_run0 : Option (Grid 12) := box27686_23_gram1452_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1452_run0_eq : (box27686_23_gram1444_right.bind (run row27686Orientation.signs 12 0x5031507363725371973140313270914375a1a47143717031)) = box27686_23_gram1452_run0 := by decide +kernel

private theorem box27686_23_gram1452_run : box27686_23_gram1444_right.bind (run row27686Orientation.signs 12 0x5031507363725371973140313270914375a1a47143717031) = box27686_23_gram1452_run0 :=
  box27686_23_gram1452_run0_eq

private def box27686_23_gram1452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1452_run0 0 0 1 10 (151290085734442) false).map Grid.toRows)
private def box27686_23_gram1452_left : Option (Grid 12) := box27686_23_gram1452_leftRows.map Grid.ofRows
private theorem box27686_23_gram1452_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1452_run0 0 0 1 10 (151290085734442) false = box27686_23_gram1452_left := by decide +kernel

private def box27686_23_gram1452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1452_run0 0 0 1 10 (151290085734442) true).map Grid.toRows)
private def box27686_23_gram1452_right : Option (Grid 12) := box27686_23_gram1452_rightRows.map Grid.ofRows
private theorem box27686_23_gram1452_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1452_run0 0 0 1 10 (151290085734442) true = box27686_23_gram1452_right := by decide +kernel

private def box27686_23_gram1453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1452_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a2732173a62132a061a5a2732173a62132a0a940984061a5a62161a590a3a2732173a62132a061a5a273a62132a0a94061a590a321738073a6536352a051503132a06320605284715371a341a94084a787a3a2735273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_23_gram1453_run0 : Option (Grid 12) := box27686_23_gram1453_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1453_run0_eq : (box27686_23_gram1452_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a2732173a62132a061a5a2732173a62132a0a940984061a5a62161a590a3a2732173a62132a061a5a273a62132a0a94061a590a321738073a6536352a051503132a06320605284715371a341a94084a787a3a2735273a07375a1a471a051a341)) = box27686_23_gram1453_run0 := by decide +kernel

private def box27686_23_gram1453_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1453_run0.bind (run row27686Orientation.signs 19 0x61a5a62161a5a2732173a62132a061a5a2732173a62132a0a940984061a5a62161a590a3a273))).map Grid.toRows)
private def box27686_23_gram1453_run32 : Option (Grid 12) := box27686_23_gram1453_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1453_run32_eq : (box27686_23_gram1453_run0.bind (run row27686Orientation.signs 19 0x61a5a62161a5a2732173a62132a061a5a2732173a62132a0a940984061a5a62161a590a3a273)) = box27686_23_gram1453_run32 := by decide +kernel

private theorem box27686_23_gram1453_run : box27686_23_gram1452_left.bind (run row27686Orientation.signs 51 0x61a5a62161a5a2732173a62132a061a5a2732173a62132a0a940984061a5a62161a590a3a2732173a62132a061a5a273a62132a0a94061a590a321738073a6536352a051503132a06320605284715371a341a94084a787a3a2735273a07375a1a471a051a341) = box27686_23_gram1453_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x61a5a62161a5a2732173a62132a061a5a2732173a62132a0a940984061a5a62161a590a3a2732173a62132a061a5a273a62132a0a94061a590a321738073a6536352a051503132a06320605284715371a341a94084a787a3a2735273a07375a1a471a051a341 box27686_23_gram1453_run0_eq (box27686_23_gram1453_run32_eq)

private def box27686_23_gram1453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1453_run32 0 0 3 7 (24760380722336) false).map Grid.toRows)
private def box27686_23_gram1453_left : Option (Grid 12) := box27686_23_gram1453_leftRows.map Grid.ofRows
private theorem box27686_23_gram1453_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1453_run32 0 0 3 7 (24760380722336) false = box27686_23_gram1453_left := by decide +kernel

private def box27686_23_gram1453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1453_run32 0 0 3 7 (24760380722336) true).map Grid.toRows)
private def box27686_23_gram1453_right : Option (Grid 12) := box27686_23_gram1453_rightRows.map Grid.ofRows
private theorem box27686_23_gram1453_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1453_run32 0 0 3 7 (24760380722336) true = box27686_23_gram1453_right := by decide +kernel

private def box27686_23_gram1454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1453_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69873967186217621632186b996b898b661a59671a62186217621974086b961a59873a2738273217382a196714031a621327098409740914061a587a390a38493a2732173a0738073914376a243717031a6213270))).map Grid.toRows)
private def box27686_23_gram1454_run0 : Option (Grid 12) := box27686_23_gram1454_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1454_run0_eq : (box27686_23_gram1453_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69873967186217621632186b996b898b661a59671a62186217621974086b961a59873a2738273217382a196714031a621327098409740914061a587a390a38493a2732173a0738073914376a243717031a6213270)) = box27686_23_gram1454_run0 := by decide +kernel

private def box27686_23_gram1454_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1454_run0.bind (run row27686Orientation.signs 14 0x63b996b8b39898b69873967186217621632186b996b898b661a59671))).map Grid.toRows)
private def box27686_23_gram1454_run32 : Option (Grid 12) := box27686_23_gram1454_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1454_run32_eq : (box27686_23_gram1454_run0.bind (run row27686Orientation.signs 14 0x63b996b8b39898b69873967186217621632186b996b898b661a59671)) = box27686_23_gram1454_run32 := by decide +kernel

private theorem box27686_23_gram1454_run : box27686_23_gram1453_left.bind (run row27686Orientation.signs 46 0x63b996b8b39898b69873967186217621632186b996b898b661a59671a62186217621974086b961a59873a2738273217382a196714031a621327098409740914061a587a390a38493a2732173a0738073914376a243717031a6213270) = box27686_23_gram1454_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x63b996b8b39898b69873967186217621632186b996b898b661a59671a62186217621974086b961a59873a2738273217382a196714031a621327098409740914061a587a390a38493a2732173a0738073914376a243717031a6213270 box27686_23_gram1454_run0_eq (box27686_23_gram1454_run32_eq)

def box27686_23_gram1454 : Tree 12 := .close 46 0x63b996b8b39898b69873967186217621632186b996b898b661a59671a62186217621974086b961a59873a2738273217382a196714031a621327098409740914061a587a390a38493a2732173a0738073914376a243717031a6213270
private theorem box27686_23_gram1454_checked : box27686_23_gram1454.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1453_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1454_run (by decide +kernel)

private def box27686_23_gram1455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1453_right.bind (run row27686Orientation.signs 32 0x63b8b39898b698739671862176216321974086b996b898b661a590a3987382a19671a62186217621a9409740914086b961a590a39873a27382732173914382a196714031a6213270a94098409740914043a761a587a390a38493a2732173a0738073914376a2a37143717031a6213270))).map Grid.toRows)
private def box27686_23_gram1455_run0 : Option (Grid 12) := box27686_23_gram1455_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1455_run0_eq : (box27686_23_gram1453_right.bind (run row27686Orientation.signs 32 0x63b8b39898b698739671862176216321974086b996b898b661a590a3987382a19671a62186217621a9409740914086b961a590a39873a27382732173914382a196714031a6213270a94098409740914043a761a587a390a38493a2732173a0738073914376a2a37143717031a6213270)) = box27686_23_gram1455_run0 := by decide +kernel

private def box27686_23_gram1455_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1455_run0.bind (run row27686Orientation.signs 24 0x63b8b39898b698739671862176216321974086b996b898b661a590a3987382a19671a62186217621a9409740914086b9))).map Grid.toRows)
private def box27686_23_gram1455_run32 : Option (Grid 12) := box27686_23_gram1455_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1455_run32_eq : (box27686_23_gram1455_run0.bind (run row27686Orientation.signs 24 0x63b8b39898b698739671862176216321974086b996b898b661a590a3987382a19671a62186217621a9409740914086b9)) = box27686_23_gram1455_run32 := by decide +kernel

private theorem box27686_23_gram1455_run : box27686_23_gram1453_right.bind (run row27686Orientation.signs 56 0x63b8b39898b698739671862176216321974086b996b898b661a590a3987382a19671a62186217621a9409740914086b961a590a39873a27382732173914382a196714031a6213270a94098409740914043a761a587a390a38493a2732173a0738073914376a2a37143717031a6213270) = box27686_23_gram1455_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x63b8b39898b698739671862176216321974086b996b898b661a590a3987382a19671a62186217621a9409740914086b961a590a39873a27382732173914382a196714031a6213270a94098409740914043a761a587a390a38493a2732173a0738073914376a2a37143717031a6213270 box27686_23_gram1455_run0_eq (box27686_23_gram1455_run32_eq)

def box27686_23_gram1455 : Tree 12 := .close 56 0x63b8b39898b698739671862176216321974086b996b898b661a590a3987382a19671a62186217621a9409740914086b961a590a39873a27382732173914382a196714031a6213270a94098409740914043a761a587a390a38493a2732173a0738073914376a2a37143717031a6213270
private theorem box27686_23_gram1455_checked : box27686_23_gram1455.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1453_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1455_run (by decide +kernel)

def box27686_23_gram1453 : Tree 12 := .split 51 0x61a5a62161a5a2732173a62132a061a5a2732173a62132a0a940984061a5a62161a590a3a2732173a62132a061a5a273a62132a0a94061a590a321738073a6536352a051503132a06320605284715371a341a94084a787a3a2735273a07375a1a471a051a341 3 7 (24760380722336) box27686_23_gram1454 box27686_23_gram1455
private theorem box27686_23_gram1453_checked : box27686_23_gram1453.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1452_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1453_run box27686_23_gram1453_left_eq box27686_23_gram1453_right_eq box27686_23_gram1454_checked box27686_23_gram1455_checked

private def box27686_23_gram1456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1452_right.bind (run row27686Orientation.signs 32 0x64316490619063a960a996b898b690a3605296716471a621862176216321a940974086b961a5a67590a39873827352738173217387a164a19671a621762132a0a9409740914061a587a375a390a3a27321736451a051a34150314031a62132a0a940984043a761a5a27321738073a653765391436352847154715371a341a031403132a084a743a7a67587a3a2735273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_23_gram1456_run0 : Option (Grid 12) := box27686_23_gram1456_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1456_run0_eq : (box27686_23_gram1452_right.bind (run row27686Orientation.signs 32 0x64316490619063a960a996b898b690a3605296716471a621862176216321a940974086b961a5a67590a39873827352738173217387a164a19671a621762132a0a9409740914061a587a375a390a3a27321736451a051a34150314031a62132a0a940984043a761a5a27321738073a653765391436352847154715371a341a031403132a084a743a7a67587a3a2735273a07375a1a471a051a341)) = box27686_23_gram1456_run0 := by decide +kernel

private def box27686_23_gram1456_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1456_run0.bind (run row27686Orientation.signs 32 0x64316490619063a960a996b898b690a3605296716471a621862176216321a940974086b961a5a67590a39873827352738173217387a164a19671a621762132a0a9409740914061a587a375a390a3a27321736451a051a3415031))).map Grid.toRows)
private def box27686_23_gram1456_run32 : Option (Grid 12) := box27686_23_gram1456_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1456_run32_eq : (box27686_23_gram1456_run0.bind (run row27686Orientation.signs 32 0x64316490619063a960a996b898b690a3605296716471a621862176216321a940974086b961a5a67590a39873827352738173217387a164a19671a621762132a0a9409740914061a587a375a390a3a27321736451a051a3415031)) = box27686_23_gram1456_run32 := by decide +kernel

private def box27686_23_gram1456_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1456_run32.bind (run row27686Orientation.signs 13 0x64316490619063a960a996b898b690a3605296716471a6218621))).map Grid.toRows)
private def box27686_23_gram1456_run64 : Option (Grid 12) := box27686_23_gram1456_run64Rows.map Grid.ofRows
private theorem box27686_23_gram1456_run64_eq : (box27686_23_gram1456_run32.bind (run row27686Orientation.signs 13 0x64316490619063a960a996b898b690a3605296716471a6218621)) = box27686_23_gram1456_run64 := by decide +kernel

private theorem box27686_23_gram1456_run : box27686_23_gram1452_right.bind (run row27686Orientation.signs 77 0x64316490619063a960a996b898b690a3605296716471a621862176216321a940974086b961a5a67590a39873827352738173217387a164a19671a621762132a0a9409740914061a587a375a390a3a27321736451a051a34150314031a62132a0a940984043a761a5a27321738073a653765391436352847154715371a341a031403132a084a743a7a67587a3a2735273a07375a1a471a051a341) = box27686_23_gram1456_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0x64316490619063a960a996b898b690a3605296716471a621862176216321a940974086b961a5a67590a39873827352738173217387a164a19671a621762132a0a9409740914061a587a375a390a3a27321736451a051a34150314031a62132a0a940984043a761a5a27321738073a653765391436352847154715371a341a031403132a084a743a7a67587a3a2735273a07375a1a471a051a341 box27686_23_gram1456_run0_eq (run_from_eq row27686Orientation.signs 32 13 0x64316490619063a960a996b898b690a3605296716471a621862176216321a940974086b961a5a67590a39873827352738173217387a164a19671a621762132a0a9409740914061a587a375a390a3a27321736451a051a3415031 box27686_23_gram1456_run32_eq (box27686_23_gram1456_run64_eq))

def box27686_23_gram1456 : Tree 12 := .close 77 0x64316490619063a960a996b898b690a3605296716471a621862176216321a940974086b961a5a67590a39873827352738173217387a164a19671a621762132a0a9409740914061a587a375a390a3a27321736451a051a34150314031a62132a0a940984043a761a5a27321738073a653765391436352847154715371a341a031403132a084a743a7a67587a3a2735273a07375a1a471a051a341
private theorem box27686_23_gram1456_checked : box27686_23_gram1456.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1452_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1456_run (by decide +kernel)

def box27686_23_gram1452 : Tree 12 := .split 12 0x5031507363725371973140313270914375a1a47143717031 1 10 (151290085734442) box27686_23_gram1453 box27686_23_gram1456
private theorem box27686_23_gram1452_checked : box27686_23_gram1452.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1444_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1452_run box27686_23_gram1452_left_eq box27686_23_gram1452_right_eq box27686_23_gram1453_checked box27686_23_gram1456_checked

def box27686_23_gram1444 : Tree 12 := .split 0 0x0 1 7 (-82972851789727) box27686_23_gram1445 box27686_23_gram1452
theorem box27686_23_gram1444_checked : box27686_23_gram1444.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1443_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1444_run box27686_23_gram1444_left_eq box27686_23_gram1444_right_eq box27686_23_gram1445_checked box27686_23_gram1452_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
