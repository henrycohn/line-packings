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
private theorem box27686_24_gram1547_run : box27686_24_gram1533_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1533_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1533_right

private def box27686_24_gram1547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1533_right 0 0 1 7 (-83406183512807) false).map Grid.toRows)
private def box27686_24_gram1547_left : Option (Grid 12) := box27686_24_gram1547_leftRows.map Grid.ofRows
private theorem box27686_24_gram1547_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1533_right 0 0 1 7 (-83406183512807) false = box27686_24_gram1547_left := by decide +kernel

private def box27686_24_gram1547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1533_right 0 0 1 7 (-83406183512807) true).map Grid.toRows)
private def box27686_24_gram1547_right : Option (Grid 12) := box27686_24_gram1547_rightRows.map Grid.ofRows
private theorem box27686_24_gram1547_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1533_right 0 0 1 7 (-83406183512807) true = box27686_24_gram1547_right := by decide +kernel

private def box27686_24_gram1548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1547_left.bind (run row27686Orientation.signs 8 0x807387a3a34140315073437197317031))).map Grid.toRows)
private def box27686_24_gram1548_run0 : Option (Grid 12) := box27686_24_gram1548_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1548_run0_eq : (box27686_24_gram1547_left.bind (run row27686Orientation.signs 8 0x807387a3a34140315073437197317031)) = box27686_24_gram1548_run0 := by decide +kernel

private theorem box27686_24_gram1548_run : box27686_24_gram1547_left.bind (run row27686Orientation.signs 8 0x807387a3a34140315073437197317031) = box27686_24_gram1548_run0 :=
  box27686_24_gram1548_run0_eq

private def box27686_24_gram1548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1548_run0 0 0 1 10 (151587809946824) false).map Grid.toRows)
private def box27686_24_gram1548_left : Option (Grid 12) := box27686_24_gram1548_leftRows.map Grid.ofRows
private theorem box27686_24_gram1548_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1548_run0 0 0 1 10 (151587809946824) false = box27686_24_gram1548_left := by decide +kernel

private def box27686_24_gram1548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1548_run0 0 0 1 10 (151587809946824) true).map Grid.toRows)
private def box27686_24_gram1548_right : Option (Grid 12) := box27686_24_gram1548_rightRows.map Grid.ofRows
private theorem box27686_24_gram1548_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1548_run0 0 0 1 10 (151587809946824) true = box27686_24_gram1548_right := by decide +kernel

private def box27686_24_gram1549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1548_left.bind (run row27686Orientation.signs 8 0x984084938471984084a775a1a471a051))).map Grid.toRows)
private def box27686_24_gram1549_run0 : Option (Grid 12) := box27686_24_gram1549_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1549_run0_eq : (box27686_24_gram1548_left.bind (run row27686Orientation.signs 8 0x984084938471984084a775a1a471a051)) = box27686_24_gram1549_run0 := by decide +kernel

private theorem box27686_24_gram1549_run : box27686_24_gram1548_left.bind (run row27686Orientation.signs 8 0x984084938471984084a775a1a471a051) = box27686_24_gram1549_run0 :=
  box27686_24_gram1549_run0_eq

private def box27686_24_gram1549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1549_run0 0 0 3 7 (36994971406360) false).map Grid.toRows)
private def box27686_24_gram1549_left : Option (Grid 12) := box27686_24_gram1549_leftRows.map Grid.ofRows
private theorem box27686_24_gram1549_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1549_run0 0 0 3 7 (36994971406360) false = box27686_24_gram1549_left := by decide +kernel

private def box27686_24_gram1549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1549_run0 0 0 3 7 (36994971406360) true).map Grid.toRows)
private def box27686_24_gram1549_right : Option (Grid 12) := box27686_24_gram1549_rightRows.map Grid.ofRows
private theorem box27686_24_gram1549_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1549_run0 0 0 3 7 (36994971406360) true = box27686_24_gram1549_right := by decide +kernel

private def box27686_24_gram1550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1549_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621974086b996a561a590a381939873827396719571a621a940914061a5879376a2a621974061a590a3a6536352a94087a3a983a27352732173a0736372a341403132709143537143717031))).map Grid.toRows)
private def box27686_24_gram1550_run0 : Option (Grid 12) := box27686_24_gram1550_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1550_run0_eq : (box27686_24_gram1549_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621974086b996a561a590a381939873827396719571a621a940914061a5879376a2a621974061a590a3a6536352a94087a3a983a27352732173a0736372a341403132709143537143717031)) = box27686_24_gram1550_run0 := by decide +kernel

private def box27686_24_gram1550_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1550_run0.bind (run row27686Orientation.signs 11 0x86b996b898b6967186217621974086b996a561a590a3))).map Grid.toRows)
private def box27686_24_gram1550_run32 : Option (Grid 12) := box27686_24_gram1550_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1550_run32_eq : (box27686_24_gram1550_run0.bind (run row27686Orientation.signs 11 0x86b996b898b6967186217621974086b996a561a590a3)) = box27686_24_gram1550_run32 := by decide +kernel

private theorem box27686_24_gram1550_run : box27686_24_gram1549_left.bind (run row27686Orientation.signs 43 0x86b996b898b6967186217621974086b996a561a590a381939873827396719571a621a940914061a5879376a2a621974061a590a3a6536352a94087a3a983a27352732173a0736372a341403132709143537143717031) = box27686_24_gram1550_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x86b996b898b6967186217621974086b996a561a590a381939873827396719571a621a940914061a5879376a2a621974061a590a3a6536352a94087a3a983a27352732173a0736372a341403132709143537143717031 box27686_24_gram1550_run0_eq (box27686_24_gram1550_run32_eq)

def box27686_24_gram1550 : Tree 12 := .close 43 0x86b996b898b6967186217621974086b996a561a590a381939873827396719571a621a940914061a5879376a2a621974061a590a3a6536352a94087a3a983a27352732173a0736372a341403132709143537143717031
private theorem box27686_24_gram1550_checked : box27686_24_gram1550.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1549_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1550_run (by decide +kernel)

private def box27686_24_gram1551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1549_right.bind (run row27686Orientation.signs 32 0xa965a693a9839573a3829562976182617621632186b996b861a59671a6218621762161a581939873827376929672a62192a0a940914061a590a38793a65376926352a940974097a387a392a390a3a983a27352732173a0736372a34140313270a940a0739143537143717031))).map Grid.toRows)
private def box27686_24_gram1551_run0 : Option (Grid 12) := box27686_24_gram1551_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1551_run0_eq : (box27686_24_gram1549_right.bind (run row27686Orientation.signs 32 0xa965a693a9839573a3829562976182617621632186b996b861a59671a6218621762161a581939873827376929672a62192a0a940914061a590a38793a65376926352a940974097a387a392a390a3a983a27352732173a0736372a34140313270a940a0739143537143717031)) = box27686_24_gram1551_run0 := by decide +kernel

private def box27686_24_gram1551_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1551_run0.bind (run row27686Orientation.signs 22 0xa965a693a9839573a3829562976182617621632186b996b861a59671a6218621762161a58193987382737692))).map Grid.toRows)
private def box27686_24_gram1551_run32 : Option (Grid 12) := box27686_24_gram1551_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1551_run32_eq : (box27686_24_gram1551_run0.bind (run row27686Orientation.signs 22 0xa965a693a9839573a3829562976182617621632186b996b861a59671a6218621762161a58193987382737692)) = box27686_24_gram1551_run32 := by decide +kernel

private theorem box27686_24_gram1551_run : box27686_24_gram1549_right.bind (run row27686Orientation.signs 54 0xa965a693a9839573a3829562976182617621632186b996b861a59671a6218621762161a581939873827376929672a62192a0a940914061a590a38793a65376926352a940974097a387a392a390a3a983a27352732173a0736372a34140313270a940a0739143537143717031) = box27686_24_gram1551_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0xa965a693a9839573a3829562976182617621632186b996b861a59671a6218621762161a581939873827376929672a62192a0a940914061a590a38793a65376926352a940974097a387a392a390a3a983a27352732173a0736372a34140313270a940a0739143537143717031 box27686_24_gram1551_run0_eq (box27686_24_gram1551_run32_eq)

def box27686_24_gram1551 : Tree 12 := .close 54 0xa965a693a9839573a3829562976182617621632186b996b861a59671a6218621762161a581939873827376929672a62192a0a940914061a590a38793a65376926352a940974097a387a392a390a3a983a27352732173a0736372a34140313270a940a0739143537143717031
private theorem box27686_24_gram1551_checked : box27686_24_gram1551.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1549_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1551_run (by decide +kernel)

def box27686_24_gram1549 : Tree 12 := .split 8 0x984084938471984084a775a1a471a051 3 7 (36994971406360) box27686_24_gram1550 box27686_24_gram1551
private theorem box27686_24_gram1549_checked : box27686_24_gram1549.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1548_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1549_run box27686_24_gram1549_left_eq box27686_24_gram1549_right_eq box27686_24_gram1550_checked box27686_24_gram1551_checked

private def box27686_24_gram1552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1548_right.bind (run row27686Orientation.signs 10 0x5371a341984084a7a67587a375a1a471a051a341))).map Grid.toRows)
private def box27686_24_gram1552_run0 : Option (Grid 12) := box27686_24_gram1552_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1552_run0_eq : (box27686_24_gram1548_right.bind (run row27686Orientation.signs 10 0x5371a341984084a7a67587a375a1a471a051a341)) = box27686_24_gram1552_run0 := by decide +kernel

private theorem box27686_24_gram1552_run : box27686_24_gram1548_right.bind (run row27686Orientation.signs 10 0x5371a341984084a7a67587a375a1a471a051a341) = box27686_24_gram1552_run0 :=
  box27686_24_gram1552_run0_eq

private def box27686_24_gram1552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1552_run0 0 0 3 7 (36994971406360) false).map Grid.toRows)
private def box27686_24_gram1552_left : Option (Grid 12) := box27686_24_gram1552_leftRows.map Grid.ofRows
private theorem box27686_24_gram1552_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1552_run0 0 0 3 7 (36994971406360) false = box27686_24_gram1552_left := by decide +kernel

private def box27686_24_gram1552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1552_run0 0 0 3 7 (36994971406360) true).map Grid.toRows)
private def box27686_24_gram1552_right : Option (Grid 12) := box27686_24_gram1552_rightRows.map Grid.ofRows
private theorem box27686_24_gram1552_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1552_run0 0 0 3 7 (36994971406360) true = box27686_24_gram1552_right := by decide +kernel

private def box27686_24_gram1553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1552_left.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b996a561a596719571a621a9409740914061a590a3819398738273a6539143769296726352403192a0a9409740914043a787a392a390a3a27352732173a0736372a34140313270a94043a7a0737031))).map Grid.toRows)
private def box27686_24_gram1553_run0 : Option (Grid 12) := box27686_24_gram1553_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1553_run0_eq : (box27686_24_gram1552_left.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b996a561a596719571a621a9409740914061a590a3819398738273a6539143769296726352403192a0a9409740914043a787a392a390a3a27352732173a0736372a34140313270a94043a7a0737031)) = box27686_24_gram1553_run0 := by decide +kernel

private def box27686_24_gram1553_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1553_run0.bind (run row27686Orientation.signs 13 0x96b898b696718621762186b996a561a596719571a621a9409740))).map Grid.toRows)
private def box27686_24_gram1553_run32 : Option (Grid 12) := box27686_24_gram1553_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1553_run32_eq : (box27686_24_gram1553_run0.bind (run row27686Orientation.signs 13 0x96b898b696718621762186b996a561a596719571a621a9409740)) = box27686_24_gram1553_run32 := by decide +kernel

private theorem box27686_24_gram1553_run : box27686_24_gram1552_left.bind (run row27686Orientation.signs 45 0x96b898b696718621762186b996a561a596719571a621a9409740914061a590a3819398738273a6539143769296726352403192a0a9409740914043a787a392a390a3a27352732173a0736372a34140313270a94043a7a0737031) = box27686_24_gram1553_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x96b898b696718621762186b996a561a596719571a621a9409740914061a590a3819398738273a6539143769296726352403192a0a9409740914043a787a392a390a3a27352732173a0736372a34140313270a94043a7a0737031 box27686_24_gram1553_run0_eq (box27686_24_gram1553_run32_eq)

def box27686_24_gram1553 : Tree 12 := .close 45 0x96b898b696718621762186b996a561a596719571a621a9409740914061a590a3819398738273a6539143769296726352403192a0a9409740914043a787a392a390a3a27352732173a0736372a34140313270a94043a7a0737031
private theorem box27686_24_gram1553_checked : box27686_24_gram1553.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1552_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1553_run (by decide +kernel)

private def box27686_24_gram1554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1552_right.bind (run row27686Orientation.signs 32 0x96b898b69873967186217621974086b996a561a590a381939873957382739671a62161a5a6539143769296726352957132a0a9409740914087a392a390a3a2735273217376a26372a341403192a03270a94043a7a273a07353717031))).map Grid.toRows)
private def box27686_24_gram1554_run0 : Option (Grid 12) := box27686_24_gram1554_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1554_run0_eq : (box27686_24_gram1552_right.bind (run row27686Orientation.signs 32 0x96b898b69873967186217621974086b996a561a590a381939873957382739671a62161a5a6539143769296726352957132a0a9409740914087a392a390a3a2735273217376a26372a341403192a03270a94043a7a273a07353717031)) = box27686_24_gram1554_run0 := by decide +kernel

private def box27686_24_gram1554_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1554_run0.bind (run row27686Orientation.signs 14 0x96b898b69873967186217621974086b996a561a590a3819398739573))).map Grid.toRows)
private def box27686_24_gram1554_run32 : Option (Grid 12) := box27686_24_gram1554_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1554_run32_eq : (box27686_24_gram1554_run0.bind (run row27686Orientation.signs 14 0x96b898b69873967186217621974086b996a561a590a3819398739573)) = box27686_24_gram1554_run32 := by decide +kernel

private theorem box27686_24_gram1554_run : box27686_24_gram1552_right.bind (run row27686Orientation.signs 46 0x96b898b69873967186217621974086b996a561a590a381939873957382739671a62161a5a6539143769296726352957132a0a9409740914087a392a390a3a2735273217376a26372a341403192a03270a94043a7a273a07353717031) = box27686_24_gram1554_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x96b898b69873967186217621974086b996a561a590a381939873957382739671a62161a5a6539143769296726352957132a0a9409740914087a392a390a3a2735273217376a26372a341403192a03270a94043a7a273a07353717031 box27686_24_gram1554_run0_eq (box27686_24_gram1554_run32_eq)

def box27686_24_gram1554 : Tree 12 := .close 46 0x96b898b69873967186217621974086b996a561a590a381939873957382739671a62161a5a6539143769296726352957132a0a9409740914087a392a390a3a2735273217376a26372a341403192a03270a94043a7a273a07353717031
private theorem box27686_24_gram1554_checked : box27686_24_gram1554.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1552_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1554_run (by decide +kernel)

def box27686_24_gram1552 : Tree 12 := .split 10 0x5371a341984084a7a67587a375a1a471a051a341 3 7 (36994971406360) box27686_24_gram1553 box27686_24_gram1554
private theorem box27686_24_gram1552_checked : box27686_24_gram1552.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1548_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1552_run box27686_24_gram1552_left_eq box27686_24_gram1552_right_eq box27686_24_gram1553_checked box27686_24_gram1554_checked

def box27686_24_gram1548 : Tree 12 := .split 8 0x807387a3a34140315073437197317031 1 10 (151587809946824) box27686_24_gram1549 box27686_24_gram1552
private theorem box27686_24_gram1548_checked : box27686_24_gram1548.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1547_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1548_run box27686_24_gram1548_left_eq box27686_24_gram1548_right_eq box27686_24_gram1549_checked box27686_24_gram1552_checked

private def box27686_24_gram1555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1547_right.bind (run row27686Orientation.signs 4 0x6372327043717031))).map Grid.toRows)
private def box27686_24_gram1555_run0 : Option (Grid 12) := box27686_24_gram1555_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1555_run0_eq : (box27686_24_gram1547_right.bind (run row27686Orientation.signs 4 0x6372327043717031)) = box27686_24_gram1555_run0 := by decide +kernel

private theorem box27686_24_gram1555_run : box27686_24_gram1547_right.bind (run row27686Orientation.signs 4 0x6372327043717031) = box27686_24_gram1555_run0 :=
  box27686_24_gram1555_run0_eq

private def box27686_24_gram1555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1555_run0 0 0 1 10 (151587809946824) false).map Grid.toRows)
private def box27686_24_gram1555_left : Option (Grid 12) := box27686_24_gram1555_leftRows.map Grid.ofRows
private theorem box27686_24_gram1555_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1555_run0 0 0 1 10 (151587809946824) false = box27686_24_gram1555_left := by decide +kernel

private def box27686_24_gram1555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1555_run0 0 0 1 10 (151587809946824) true).map Grid.toRows)
private def box27686_24_gram1555_right : Option (Grid 12) := box27686_24_gram1555_rightRows.map Grid.ofRows
private theorem box27686_24_gram1555_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1555_run0 0 0 1 10 (151587809946824) true = box27686_24_gram1555_right := by decide +kernel

private def box27686_24_gram1556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1555_left.bind (run row27686Orientation.signs 11 0x9840807350738471403184a787a387a175a1a471a341))).map Grid.toRows)
private def box27686_24_gram1556_run0 : Option (Grid 12) := box27686_24_gram1556_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1556_run0_eq : (box27686_24_gram1555_left.bind (run row27686Orientation.signs 11 0x9840807350738471403184a787a387a175a1a471a341)) = box27686_24_gram1556_run0 := by decide +kernel

private theorem box27686_24_gram1556_run : box27686_24_gram1555_left.bind (run row27686Orientation.signs 11 0x9840807350738471403184a787a387a175a1a471a341) = box27686_24_gram1556_run0 :=
  box27686_24_gram1556_run0_eq

private def box27686_24_gram1556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1556_run0 0 0 3 7 (36994971406360) false).map Grid.toRows)
private def box27686_24_gram1556_left : Option (Grid 12) := box27686_24_gram1556_leftRows.map Grid.ofRows
private theorem box27686_24_gram1556_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1556_run0 0 0 3 7 (36994971406360) false = box27686_24_gram1556_left := by decide +kernel

private def box27686_24_gram1556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1556_run0 0 0 3 7 (36994971406360) true).map Grid.toRows)
private def box27686_24_gram1556_right : Option (Grid 12) := box27686_24_gram1556_rightRows.map Grid.ofRows
private theorem box27686_24_gram1556_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1556_run0 0 0 3 7 (36994971406360) true = box27686_24_gram1556_right := by decide +kernel

private def box27686_24_gram1557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1556_left.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b961a58193987396719731a62176219740914061a590a38273914382a14031a621a940984043a761a587a390a38493a27321738073a65376536352a051a341973150313270a9405273a0739143a3715371437170313270))).map Grid.toRows)
private def box27686_24_gram1557_run0 : Option (Grid 12) := box27686_24_gram1557_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1557_run0_eq : (box27686_24_gram1556_left.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b961a58193987396719731a62176219740914061a590a38273914382a14031a621a940984043a761a587a390a38493a27321738073a65376536352a051a341973150313270a9405273a0739143a3715371437170313270)) = box27686_24_gram1557_run0 := by decide +kernel

private def box27686_24_gram1557_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1557_run0.bind (run row27686Orientation.signs 17 0x96b898b696718621762186b961a58193987396719731a62176219740914061a590a3))).map Grid.toRows)
private def box27686_24_gram1557_run32 : Option (Grid 12) := box27686_24_gram1557_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1557_run32_eq : (box27686_24_gram1557_run0.bind (run row27686Orientation.signs 17 0x96b898b696718621762186b961a58193987396719731a62176219740914061a590a3)) = box27686_24_gram1557_run32 := by decide +kernel

private theorem box27686_24_gram1557_run : box27686_24_gram1556_left.bind (run row27686Orientation.signs 49 0x96b898b696718621762186b961a58193987396719731a62176219740914061a590a38273914382a14031a621a940984043a761a587a390a38493a27321738073a65376536352a051a341973150313270a9405273a0739143a3715371437170313270) = box27686_24_gram1557_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x96b898b696718621762186b961a58193987396719731a62176219740914061a590a38273914382a14031a621a940984043a761a587a390a38493a27321738073a65376536352a051a341973150313270a9405273a0739143a3715371437170313270 box27686_24_gram1557_run0_eq (box27686_24_gram1557_run32_eq)

def box27686_24_gram1557 : Tree 12 := .close 49 0x96b898b696718621762186b961a58193987396719731a62176219740914061a590a38273914382a14031a621a940984043a761a587a390a38493a27321738073a65376536352a051a341973150313270a9405273a0739143a3715371437170313270
private theorem box27686_24_gram1557_checked : box27686_24_gram1557.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1556_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1557_run (by decide +kernel)

private def box27686_24_gram1558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1556_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69873967197318621762163219740914086b961a58193987382739143967197319031a62176219740914061a587a382a197314031a62143a761a5a2732173a6537653914390436352a34132709840849352738073a3715371437170313270))).map Grid.toRows)
private def box27686_24_gram1558_run0 : Option (Grid 12) := box27686_24_gram1558_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1558_run0_eq : (box27686_24_gram1556_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69873967197318621762163219740914086b961a58193987382739143967197319031a62176219740914061a587a382a197314031a62143a761a5a2732173a6537653914390436352a34132709840849352738073a3715371437170313270)) = box27686_24_gram1558_run0 := by decide +kernel

private def box27686_24_gram1558_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1558_run0.bind (run row27686Orientation.signs 19 0x63b996b8b39898b69873967197318621762163219740914086b961a581939873827391439671))).map Grid.toRows)
private def box27686_24_gram1558_run32 : Option (Grid 12) := box27686_24_gram1558_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1558_run32_eq : (box27686_24_gram1558_run0.bind (run row27686Orientation.signs 19 0x63b996b8b39898b69873967197318621762163219740914086b961a581939873827391439671)) = box27686_24_gram1558_run32 := by decide +kernel

private theorem box27686_24_gram1558_run : box27686_24_gram1556_right.bind (run row27686Orientation.signs 51 0x63b996b8b39898b69873967197318621762163219740914086b961a58193987382739143967197319031a62176219740914061a587a382a197314031a62143a761a5a2732173a6537653914390436352a34132709840849352738073a3715371437170313270) = box27686_24_gram1558_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x63b996b8b39898b69873967197318621762163219740914086b961a58193987382739143967197319031a62176219740914061a587a382a197314031a62143a761a5a2732173a6537653914390436352a34132709840849352738073a3715371437170313270 box27686_24_gram1558_run0_eq (box27686_24_gram1558_run32_eq)

def box27686_24_gram1558 : Tree 12 := .close 51 0x63b996b8b39898b69873967197318621762163219740914086b961a58193987382739143967197319031a62176219740914061a587a382a197314031a62143a761a5a2732173a6537653914390436352a34132709840849352738073a3715371437170313270
private theorem box27686_24_gram1558_checked : box27686_24_gram1558.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1556_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1558_run (by decide +kernel)

def box27686_24_gram1556 : Tree 12 := .split 11 0x9840807350738471403184a787a387a175a1a471a341 3 7 (36994971406360) box27686_24_gram1557 box27686_24_gram1558
private theorem box27686_24_gram1556_checked : box27686_24_gram1556.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1555_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1556_run box27686_24_gram1556_left_eq box27686_24_gram1556_right_eq box27686_24_gram1557_checked box27686_24_gram1558_checked

private def box27686_24_gram1559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1555_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a2732173a62132a061a5a621914061a590a3a273a62132a061a5a273a62132a0a94061a5a273a3414031a621974043a761a587a390a32173914376929671a34197314031a62192a032a0a9409740914043a761a592a390a3a2732173a65391436352a051a34197315031a940984084a743a780a35273a0739143904376a25371a3415041403143a7a67587a3a27375a1a471a341))).map Grid.toRows)
private def box27686_24_gram1559_run0 : Option (Grid 12) := box27686_24_gram1559_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1559_run0_eq : (box27686_24_gram1555_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a2732173a62132a061a5a621914061a590a3a273a62132a061a5a273a62132a0a94061a5a273a3414031a621974043a761a587a390a32173914376929671a34197314031a62192a032a0a9409740914043a761a592a390a3a2732173a65391436352a051a34197315031a940984084a743a780a35273a0739143904376a25371a3415041403143a7a67587a3a27375a1a471a341)) = box27686_24_gram1559_run0 := by decide +kernel

private def box27686_24_gram1559_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1559_run0.bind (run row27686Orientation.signs 32 0x61a5a62161a5a2732173a62132a061a5a621914061a590a3a273a62132a061a5a273a62132a0a94061a5a273a3414031a621974043a761a587a390a32173914376929671a34197314031a62192a032a0a9409740914043a761a5))).map Grid.toRows)
private def box27686_24_gram1559_run32 : Option (Grid 12) := box27686_24_gram1559_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1559_run32_eq : (box27686_24_gram1559_run0.bind (run row27686Orientation.signs 32 0x61a5a62161a5a2732173a62132a061a5a621914061a590a3a273a62132a061a5a273a62132a0a94061a5a273a3414031a621974043a761a587a390a32173914376929671a34197314031a62192a032a0a9409740914043a761a5)) = box27686_24_gram1559_run32 := by decide +kernel

private def box27686_24_gram1559_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1559_run32.bind (run row27686Orientation.signs 13 0x61a5a62161a5a2732173a62132a061a5a621914061a590a3a273))).map Grid.toRows)
private def box27686_24_gram1559_run64 : Option (Grid 12) := box27686_24_gram1559_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1559_run64_eq : (box27686_24_gram1559_run32.bind (run row27686Orientation.signs 13 0x61a5a62161a5a2732173a62132a061a5a621914061a590a3a273)) = box27686_24_gram1559_run64 := by decide +kernel

private theorem box27686_24_gram1559_run : box27686_24_gram1555_right.bind (run row27686Orientation.signs 77 0x61a5a62161a5a2732173a62132a061a5a621914061a590a3a273a62132a061a5a273a62132a0a94061a5a273a3414031a621974043a761a587a390a32173914376929671a34197314031a62192a032a0a9409740914043a761a592a390a3a2732173a65391436352a051a34197315031a940984084a743a780a35273a0739143904376a25371a3415041403143a7a67587a3a27375a1a471a341) = box27686_24_gram1559_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0x61a5a62161a5a2732173a62132a061a5a621914061a590a3a273a62132a061a5a273a62132a0a94061a5a273a3414031a621974043a761a587a390a32173914376929671a34197314031a62192a032a0a9409740914043a761a592a390a3a2732173a65391436352a051a34197315031a940984084a743a780a35273a0739143904376a25371a3415041403143a7a67587a3a27375a1a471a341 box27686_24_gram1559_run0_eq (run_from_eq row27686Orientation.signs 32 13 0x61a5a62161a5a2732173a62132a061a5a621914061a590a3a273a62132a061a5a273a62132a0a94061a5a273a3414031a621974043a761a587a390a32173914376929671a34197314031a62192a032a0a9409740914043a761a5 box27686_24_gram1559_run32_eq (box27686_24_gram1559_run64_eq))

private def box27686_24_gram1559_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1559_run64 0 0 3 7 (36994971406360) false).map Grid.toRows)
private def box27686_24_gram1559_left : Option (Grid 12) := box27686_24_gram1559_leftRows.map Grid.ofRows
private theorem box27686_24_gram1559_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1559_run64 0 0 3 7 (36994971406360) false = box27686_24_gram1559_left := by decide +kernel

private def box27686_24_gram1559_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1559_run64 0 0 3 7 (36994971406360) true).map Grid.toRows)
private def box27686_24_gram1559_right : Option (Grid 12) := box27686_24_gram1559_rightRows.map Grid.ofRows
private theorem box27686_24_gram1559_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1559_run64 0 0 3 7 (36994971406360) true = box27686_24_gram1559_right := by decide +kernel

private def box27686_24_gram1560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1559_left.bind (run row27686Orientation.signs 32 0x70627691609160819671976197317621914086b996b898b661a5a67575a390a398732173a073807391439671a34197314031a621862176213270a9409740914086b943a761a587a390a381939873a27382732173a073914396715371437197317031a62176213270))).map Grid.toRows)
private def box27686_24_gram1560_run0 : Option (Grid 12) := box27686_24_gram1560_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1560_run0_eq : (box27686_24_gram1559_left.bind (run row27686Orientation.signs 32 0x70627691609160819671976197317621914086b996b898b661a5a67575a390a398732173a073807391439671a34197314031a621862176213270a9409740914086b943a761a587a390a381939873a27382732173a073914396715371437197317031a62176213270)) = box27686_24_gram1560_run0 := by decide +kernel

private def box27686_24_gram1560_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1560_run0.bind (run row27686Orientation.signs 20 0x70627691609160819671976197317621914086b996b898b661a5a67575a390a398732173a0738073))).map Grid.toRows)
private def box27686_24_gram1560_run32 : Option (Grid 12) := box27686_24_gram1560_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1560_run32_eq : (box27686_24_gram1560_run0.bind (run row27686Orientation.signs 20 0x70627691609160819671976197317621914086b996b898b661a5a67575a390a398732173a0738073)) = box27686_24_gram1560_run32 := by decide +kernel

private theorem box27686_24_gram1560_run : box27686_24_gram1559_left.bind (run row27686Orientation.signs 52 0x70627691609160819671976197317621914086b996b898b661a5a67575a390a398732173a073807391439671a34197314031a621862176213270a9409740914086b943a761a587a390a381939873a27382732173a073914396715371437197317031a62176213270) = box27686_24_gram1560_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x70627691609160819671976197317621914086b996b898b661a5a67575a390a398732173a073807391439671a34197314031a621862176213270a9409740914086b943a761a587a390a381939873a27382732173a073914396715371437197317031a62176213270 box27686_24_gram1560_run0_eq (box27686_24_gram1560_run32_eq)

def box27686_24_gram1560 : Tree 12 := .close 52 0x70627691609160819671976197317621914086b996b898b661a5a67575a390a398732173a073807391439671a34197314031a621862176213270a9409740914086b943a761a587a390a381939873a27382732173a073914396715371437197317031a62176213270
private theorem box27686_24_gram1560_checked : box27686_24_gram1560.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1559_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1560_run (by decide +kernel)

private def box27686_24_gram1561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1559_right.bind (run row27686Orientation.signs 32 0x76327691967197619731914063a996b898b661a59873914390439671a3414031a621862176213270a940974086b943a787a381939873a27382732173a07396716371703176213270))).map Grid.toRows)
private def box27686_24_gram1561_run0 : Option (Grid 12) := box27686_24_gram1561_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1561_run0_eq : (box27686_24_gram1559_right.bind (run row27686Orientation.signs 32 0x76327691967197619731914063a996b898b661a59873914390439671a3414031a621862176213270a940974086b943a787a381939873a27382732173a07396716371703176213270)) = box27686_24_gram1561_run0 := by decide +kernel

private def box27686_24_gram1561_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1561_run0.bind (run row27686Orientation.signs 4 0x7632769196719761))).map Grid.toRows)
private def box27686_24_gram1561_run32 : Option (Grid 12) := box27686_24_gram1561_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1561_run32_eq : (box27686_24_gram1561_run0.bind (run row27686Orientation.signs 4 0x7632769196719761)) = box27686_24_gram1561_run32 := by decide +kernel

private theorem box27686_24_gram1561_run : box27686_24_gram1559_right.bind (run row27686Orientation.signs 36 0x76327691967197619731914063a996b898b661a59873914390439671a3414031a621862176213270a940974086b943a787a381939873a27382732173a07396716371703176213270) = box27686_24_gram1561_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x76327691967197619731914063a996b898b661a59873914390439671a3414031a621862176213270a940974086b943a787a381939873a27382732173a07396716371703176213270 box27686_24_gram1561_run0_eq (box27686_24_gram1561_run32_eq)

def box27686_24_gram1561 : Tree 12 := .close 36 0x76327691967197619731914063a996b898b661a59873914390439671a3414031a621862176213270a940974086b943a787a381939873a27382732173a07396716371703176213270
private theorem box27686_24_gram1561_checked : box27686_24_gram1561.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1559_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1561_run (by decide +kernel)

def box27686_24_gram1559 : Tree 12 := .split 77 0x61a5a62161a5a2732173a62132a061a5a621914061a590a3a273a62132a061a5a273a62132a0a94061a5a273a3414031a621974043a761a587a390a32173914376929671a34197314031a62192a032a0a9409740914043a761a592a390a3a2732173a65391436352a051a34197315031a940984084a743a780a35273a0739143904376a25371a3415041403143a7a67587a3a27375a1a471a341 3 7 (36994971406360) box27686_24_gram1560 box27686_24_gram1561
private theorem box27686_24_gram1559_checked : box27686_24_gram1559.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1555_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1559_run box27686_24_gram1559_left_eq box27686_24_gram1559_right_eq box27686_24_gram1560_checked box27686_24_gram1561_checked

def box27686_24_gram1555 : Tree 12 := .split 4 0x6372327043717031 1 10 (151587809946824) box27686_24_gram1556 box27686_24_gram1559
private theorem box27686_24_gram1555_checked : box27686_24_gram1555.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1547_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1555_run box27686_24_gram1555_left_eq box27686_24_gram1555_right_eq box27686_24_gram1556_checked box27686_24_gram1559_checked

def box27686_24_gram1547 : Tree 12 := .split 0 0x0 1 7 (-83406183512807) box27686_24_gram1548 box27686_24_gram1555
theorem box27686_24_gram1547_checked : box27686_24_gram1547.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1533_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1547_run box27686_24_gram1547_left_eq box27686_24_gram1547_right_eq box27686_24_gram1548_checked box27686_24_gram1555_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
