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
private theorem box27686_24_gram1534_run : box27686_24_gram1533_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1533_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1533_left

private def box27686_24_gram1534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1533_left 0 0 1 7 (-83406183512807) false).map Grid.toRows)
private def box27686_24_gram1534_left : Option (Grid 12) := box27686_24_gram1534_leftRows.map Grid.ofRows
private theorem box27686_24_gram1534_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1533_left 0 0 1 7 (-83406183512807) false = box27686_24_gram1534_left := by decide +kernel

private def box27686_24_gram1534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1533_left 0 0 1 7 (-83406183512807) true).map Grid.toRows)
private def box27686_24_gram1534_right : Option (Grid 12) := box27686_24_gram1534_rightRows.map Grid.ofRows
private theorem box27686_24_gram1534_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1533_left 0 0 1 7 (-83406183512807) true = box27686_24_gram1534_right := by decide +kernel

private def box27686_24_gram1535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1534_left.bind (run row27686Orientation.signs 14 0x9840849398408073847184a787a3a341973140319143a47143717031))).map Grid.toRows)
private def box27686_24_gram1535_run0 : Option (Grid 12) := box27686_24_gram1535_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1535_run0_eq : (box27686_24_gram1534_left.bind (run row27686Orientation.signs 14 0x9840849398408073847184a787a3a341973140319143a47143717031)) = box27686_24_gram1535_run0 := by decide +kernel

private theorem box27686_24_gram1535_run : box27686_24_gram1534_left.bind (run row27686Orientation.signs 14 0x9840849398408073847184a787a3a341973140319143a47143717031) = box27686_24_gram1535_run0 :=
  box27686_24_gram1535_run0_eq

private def box27686_24_gram1535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1535_run0 0 0 1 10 (151587809946824) false).map Grid.toRows)
private def box27686_24_gram1535_left : Option (Grid 12) := box27686_24_gram1535_leftRows.map Grid.ofRows
private theorem box27686_24_gram1535_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1535_run0 0 0 1 10 (151587809946824) false = box27686_24_gram1535_left := by decide +kernel

private def box27686_24_gram1535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1535_run0 0 0 1 10 (151587809946824) true).map Grid.toRows)
private def box27686_24_gram1535_right : Option (Grid 12) := box27686_24_gram1535_rightRows.map Grid.ofRows
private theorem box27686_24_gram1535_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1535_run0 0 0 1 10 (151587809946824) true = box27686_24_gram1535_right := by decide +kernel

private def box27686_24_gram1536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1535_left.bind (run row27686Orientation.signs 3 0xa34175a1a471))).map Grid.toRows)
private def box27686_24_gram1536_run0 : Option (Grid 12) := box27686_24_gram1536_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1536_run0_eq : (box27686_24_gram1535_left.bind (run row27686Orientation.signs 3 0xa34175a1a471)) = box27686_24_gram1536_run0 := by decide +kernel

private theorem box27686_24_gram1536_run : box27686_24_gram1535_left.bind (run row27686Orientation.signs 3 0xa34175a1a471) = box27686_24_gram1536_run0 :=
  box27686_24_gram1536_run0_eq

private def box27686_24_gram1536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1536_run0 0 0 3 7 (25173532746442) false).map Grid.toRows)
private def box27686_24_gram1536_left : Option (Grid 12) := box27686_24_gram1536_leftRows.map Grid.ofRows
private theorem box27686_24_gram1536_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1536_run0 0 0 3 7 (25173532746442) false = box27686_24_gram1536_left := by decide +kernel

private def box27686_24_gram1536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1536_run0 0 0 3 7 (25173532746442) true).map Grid.toRows)
private def box27686_24_gram1536_right : Option (Grid 12) := box27686_24_gram1536_rightRows.map Grid.ofRows
private theorem box27686_24_gram1536_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1536_run0 0 0 3 7 (25173532746442) true = box27686_24_gram1536_right := by decide +kernel

private def box27686_24_gram1537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1536_left.bind (run row27686Orientation.signs 32 0x869186b996b898b661a59671a6218621762186b961a58193987382739671a6219740914061a590a3879376a2a621a940974061a5a653635287a3a27352732173a0736372a341403132709143a371537143717031))).map Grid.toRows)
private def box27686_24_gram1537_run0 : Option (Grid 12) := box27686_24_gram1537_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1537_run0_eq : (box27686_24_gram1536_left.bind (run row27686Orientation.signs 32 0x869186b996b898b661a59671a6218621762186b961a58193987382739671a6219740914061a590a3879376a2a621a940974061a5a653635287a3a27352732173a0736372a341403132709143a371537143717031)) = box27686_24_gram1537_run0 := by decide +kernel

private def box27686_24_gram1537_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1537_run0.bind (run row27686Orientation.signs 10 0x869186b996b898b661a59671a6218621762186b9))).map Grid.toRows)
private def box27686_24_gram1537_run32 : Option (Grid 12) := box27686_24_gram1537_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1537_run32_eq : (box27686_24_gram1537_run0.bind (run row27686Orientation.signs 10 0x869186b996b898b661a59671a6218621762186b9)) = box27686_24_gram1537_run32 := by decide +kernel

private theorem box27686_24_gram1537_run : box27686_24_gram1536_left.bind (run row27686Orientation.signs 42 0x869186b996b898b661a59671a6218621762186b961a58193987382739671a6219740914061a590a3879376a2a621a940974061a5a653635287a3a27352732173a0736372a341403132709143a371537143717031) = box27686_24_gram1537_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x869186b996b898b661a59671a6218621762186b961a58193987382739671a6219740914061a590a3879376a2a621a940974061a5a653635287a3a27352732173a0736372a341403132709143a371537143717031 box27686_24_gram1537_run0_eq (box27686_24_gram1537_run32_eq)

def box27686_24_gram1537 : Tree 12 := .close 42 0x869186b996b898b661a59671a6218621762186b961a58193987382739671a6219740914061a590a3879376a2a621a940974061a5a653635287a3a27352732173a0736372a341403132709143a371537143717031
private theorem box27686_24_gram1537_checked : box27686_24_gram1537.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1536_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1537_run (by decide +kernel)

private def box27686_24_gram1538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1536_right.bind (run row27686Orientation.signs 32 0x976276919761926196b898b661a592a39671a6218621762186b996a561a581939873827396719571a621a9409740914061a590a3879376a2a621a940974061a590a3a6536352a27352732173637240313270a94087a3a0739143a371537143717031))).map Grid.toRows)
private def box27686_24_gram1538_run0 : Option (Grid 12) := box27686_24_gram1538_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1538_run0_eq : (box27686_24_gram1536_right.bind (run row27686Orientation.signs 32 0x976276919761926196b898b661a592a39671a6218621762186b996a561a581939873827396719571a621a9409740914061a590a3879376a2a621a940974061a590a3a6536352a27352732173637240313270a94087a3a0739143a371537143717031)) = box27686_24_gram1538_run0 := by decide +kernel

private def box27686_24_gram1538_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1538_run0.bind (run row27686Orientation.signs 17 0x976276919761926196b898b661a592a39671a6218621762186b996a561a581939873))).map Grid.toRows)
private def box27686_24_gram1538_run32 : Option (Grid 12) := box27686_24_gram1538_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1538_run32_eq : (box27686_24_gram1538_run0.bind (run row27686Orientation.signs 17 0x976276919761926196b898b661a592a39671a6218621762186b996a561a581939873)) = box27686_24_gram1538_run32 := by decide +kernel

private theorem box27686_24_gram1538_run : box27686_24_gram1536_right.bind (run row27686Orientation.signs 49 0x976276919761926196b898b661a592a39671a6218621762186b996a561a581939873827396719571a621a9409740914061a590a3879376a2a621a940974061a590a3a6536352a27352732173637240313270a94087a3a0739143a371537143717031) = box27686_24_gram1538_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x976276919761926196b898b661a592a39671a6218621762186b996a561a581939873827396719571a621a9409740914061a590a3879376a2a621a940974061a590a3a6536352a27352732173637240313270a94087a3a0739143a371537143717031 box27686_24_gram1538_run0_eq (box27686_24_gram1538_run32_eq)

def box27686_24_gram1538 : Tree 12 := .close 49 0x976276919761926196b898b661a592a39671a6218621762186b996a561a581939873827396719571a621a9409740914061a590a3879376a2a621a940974061a590a3a6536352a27352732173637240313270a94087a3a0739143a371537143717031
private theorem box27686_24_gram1538_checked : box27686_24_gram1538.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1536_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1538_run (by decide +kernel)

def box27686_24_gram1536 : Tree 12 := .split 3 0xa34175a1a471 3 7 (25173532746442) box27686_24_gram1537 box27686_24_gram1538
private theorem box27686_24_gram1536_checked : box27686_24_gram1536.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1535_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1536_run box27686_24_gram1536_left_eq box27686_24_gram1536_right_eq box27686_24_gram1537_checked box27686_24_gram1538_checked

private def box27686_24_gram1539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1535_right.bind (run row27686Orientation.signs 6 0xa940a675a07375a1a471a341))).map Grid.toRows)
private def box27686_24_gram1539_run0 : Option (Grid 12) := box27686_24_gram1539_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1539_run0_eq : (box27686_24_gram1535_right.bind (run row27686Orientation.signs 6 0xa940a675a07375a1a471a341)) = box27686_24_gram1539_run0 := by decide +kernel

private theorem box27686_24_gram1539_run : box27686_24_gram1535_right.bind (run row27686Orientation.signs 6 0xa940a675a07375a1a471a341) = box27686_24_gram1539_run0 :=
  box27686_24_gram1539_run0_eq

private def box27686_24_gram1539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1539_run0 0 0 3 7 (25173532746442) false).map Grid.toRows)
private def box27686_24_gram1539_left : Option (Grid 12) := box27686_24_gram1539_leftRows.map Grid.ofRows
private theorem box27686_24_gram1539_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1539_run0 0 0 3 7 (25173532746442) false = box27686_24_gram1539_left := by decide +kernel

private def box27686_24_gram1539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1539_run0 0 0 3 7 (25173532746442) true).map Grid.toRows)
private def box27686_24_gram1539_right : Option (Grid 12) := box27686_24_gram1539_rightRows.map Grid.ofRows
private theorem box27686_24_gram1539_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1539_run0 0 0 3 7 (25173532746442) true = box27686_24_gram1539_right := by decide +kernel

private def box27686_24_gram1540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1539_left.bind (run row27686Orientation.signs 32 0x63b8b39898b698739671862176216321974086b961a596714031a621762143a761a581732173a653769296726352537192a032a0a9409740914092a390a39873a27382735273a0739143a34140313270a940974043a787a375a390a3a0736372537170313270))).map Grid.toRows)
private def box27686_24_gram1540_run0 : Option (Grid 12) := box27686_24_gram1540_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1540_run0_eq : (box27686_24_gram1539_left.bind (run row27686Orientation.signs 32 0x63b8b39898b698739671862176216321974086b961a596714031a621762143a761a581732173a653769296726352537192a032a0a9409740914092a390a39873a27382735273a0739143a34140313270a940974043a787a375a390a3a0736372537170313270)) = box27686_24_gram1540_run0 := by decide +kernel

private def box27686_24_gram1540_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1540_run0.bind (run row27686Orientation.signs 19 0x63b8b39898b698739671862176216321974086b961a596714031a621762143a761a581732173))).map Grid.toRows)
private def box27686_24_gram1540_run32 : Option (Grid 12) := box27686_24_gram1540_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1540_run32_eq : (box27686_24_gram1540_run0.bind (run row27686Orientation.signs 19 0x63b8b39898b698739671862176216321974086b961a596714031a621762143a761a581732173)) = box27686_24_gram1540_run32 := by decide +kernel

private theorem box27686_24_gram1540_run : box27686_24_gram1539_left.bind (run row27686Orientation.signs 51 0x63b8b39898b698739671862176216321974086b961a596714031a621762143a761a581732173a653769296726352537192a032a0a9409740914092a390a39873a27382735273a0739143a34140313270a940974043a787a375a390a3a0736372537170313270) = box27686_24_gram1540_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x63b8b39898b698739671862176216321974086b961a596714031a621762143a761a581732173a653769296726352537192a032a0a9409740914092a390a39873a27382735273a0739143a34140313270a940974043a787a375a390a3a0736372537170313270 box27686_24_gram1540_run0_eq (box27686_24_gram1540_run32_eq)

def box27686_24_gram1540 : Tree 12 := .close 51 0x63b8b39898b698739671862176216321974086b961a596714031a621762143a761a581732173a653769296726352537192a032a0a9409740914092a390a39873a27382735273a0739143a34140313270a940974043a787a375a390a3a0736372537170313270
private theorem box27686_24_gram1540_checked : box27686_24_gram1540.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1539_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1540_run (by decide +kernel)

private def box27686_24_gram1541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1539_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186217621632186b961a596a381939873827391439671a621a9409740914043a761a587a390a3a273a073a653914376926352a341403192a0a940974043a792a390a3a27352732173a073327063726371537170313270))).map Grid.toRows)
private def box27686_24_gram1541_run0 : Option (Grid 12) := box27686_24_gram1541_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1541_run0_eq : (box27686_24_gram1539_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186217621632186b961a596a381939873827391439671a621a9409740914043a761a587a390a3a273a073a653914376926352a341403192a0a940974043a792a390a3a27352732173a073327063726371537170313270)) = box27686_24_gram1541_run0 := by decide +kernel

private def box27686_24_gram1541_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1541_run0.bind (run row27686Orientation.signs 16 0x63b996b8b39898b6967186217621632186b961a596a381939873827391439671))).map Grid.toRows)
private def box27686_24_gram1541_run32 : Option (Grid 12) := box27686_24_gram1541_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1541_run32_eq : (box27686_24_gram1541_run0.bind (run row27686Orientation.signs 16 0x63b996b8b39898b6967186217621632186b961a596a381939873827391439671)) = box27686_24_gram1541_run32 := by decide +kernel

private theorem box27686_24_gram1541_run : box27686_24_gram1539_right.bind (run row27686Orientation.signs 48 0x63b996b8b39898b6967186217621632186b961a596a381939873827391439671a621a9409740914043a761a587a390a3a273a073a653914376926352a341403192a0a940974043a792a390a3a27352732173a073327063726371537170313270) = box27686_24_gram1541_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x63b996b8b39898b6967186217621632186b961a596a381939873827391439671a621a9409740914043a761a587a390a3a273a073a653914376926352a341403192a0a940974043a792a390a3a27352732173a073327063726371537170313270 box27686_24_gram1541_run0_eq (box27686_24_gram1541_run32_eq)

def box27686_24_gram1541 : Tree 12 := .close 48 0x63b996b8b39898b6967186217621632186b961a596a381939873827391439671a621a9409740914043a761a587a390a3a273a073a653914376926352a341403192a0a940974043a792a390a3a27352732173a073327063726371537170313270
private theorem box27686_24_gram1541_checked : box27686_24_gram1541.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1539_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1541_run (by decide +kernel)

def box27686_24_gram1539 : Tree 12 := .split 6 0xa940a675a07375a1a471a341 3 7 (25173532746442) box27686_24_gram1540 box27686_24_gram1541
private theorem box27686_24_gram1539_checked : box27686_24_gram1539.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1535_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1539_run box27686_24_gram1539_left_eq box27686_24_gram1539_right_eq box27686_24_gram1540_checked box27686_24_gram1541_checked

def box27686_24_gram1535 : Tree 12 := .split 14 0x9840849398408073847184a787a3a341973140319143a47143717031 1 10 (151587809946824) box27686_24_gram1536 box27686_24_gram1539
private theorem box27686_24_gram1535_checked : box27686_24_gram1535.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1534_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1535_run box27686_24_gram1535_left_eq box27686_24_gram1535_right_eq box27686_24_gram1536_checked box27686_24_gram1539_checked

private def box27686_24_gram1542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1534_right.bind (run row27686Orientation.signs 9 0x63729731403132709143a471537143717031))).map Grid.toRows)
private def box27686_24_gram1542_run0 : Option (Grid 12) := box27686_24_gram1542_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1542_run0_eq : (box27686_24_gram1534_right.bind (run row27686Orientation.signs 9 0x63729731403132709143a471537143717031)) = box27686_24_gram1542_run0 := by decide +kernel

private theorem box27686_24_gram1542_run : box27686_24_gram1534_right.bind (run row27686Orientation.signs 9 0x63729731403132709143a471537143717031) = box27686_24_gram1542_run0 :=
  box27686_24_gram1542_run0_eq

private def box27686_24_gram1542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1542_run0 0 0 1 10 (151587809946824) false).map Grid.toRows)
private def box27686_24_gram1542_left : Option (Grid 12) := box27686_24_gram1542_leftRows.map Grid.ofRows
private theorem box27686_24_gram1542_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1542_run0 0 0 1 10 (151587809946824) false = box27686_24_gram1542_left := by decide +kernel

private def box27686_24_gram1542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1542_run0 0 0 1 10 (151587809946824) true).map Grid.toRows)
private def box27686_24_gram1542_right : Option (Grid 12) := box27686_24_gram1542_rightRows.map Grid.ofRows
private theorem box27686_24_gram1542_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1542_run0 0 0 1 10 (151587809946824) true = box27686_24_gram1542_right := by decide +kernel

private def box27686_24_gram1543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1542_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a2732173a62132a061a590a3a273a62132a061a5a62161a5a2732173a62132a0a94061a590a3a2732173a653635232a0a9409840632060528471a0515031a2735273807350735371a34184a787a375a1a471a341))).map Grid.toRows)
private def box27686_24_gram1543_run0 : Option (Grid 12) := box27686_24_gram1543_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1543_run0_eq : (box27686_24_gram1542_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a2732173a62132a061a590a3a273a62132a061a5a62161a5a2732173a62132a0a94061a590a3a2732173a653635232a0a9409840632060528471a0515031a2735273807350735371a34184a787a375a1a471a341)) = box27686_24_gram1543_run0 := by decide +kernel

private def box27686_24_gram1543_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1543_run0.bind (run row27686Orientation.signs 13 0x61a5a62161a5a2732173a62132a061a590a3a273a62132a061a5))).map Grid.toRows)
private def box27686_24_gram1543_run32 : Option (Grid 12) := box27686_24_gram1543_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1543_run32_eq : (box27686_24_gram1543_run0.bind (run row27686Orientation.signs 13 0x61a5a62161a5a2732173a62132a061a590a3a273a62132a061a5)) = box27686_24_gram1543_run32 := by decide +kernel

private theorem box27686_24_gram1543_run : box27686_24_gram1542_left.bind (run row27686Orientation.signs 45 0x61a5a62161a5a2732173a62132a061a590a3a273a62132a061a5a62161a5a2732173a62132a0a94061a590a3a2732173a653635232a0a9409840632060528471a0515031a2735273807350735371a34184a787a375a1a471a341) = box27686_24_gram1543_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x61a5a62161a5a2732173a62132a061a590a3a273a62132a061a5a62161a5a2732173a62132a0a94061a590a3a2732173a653635232a0a9409840632060528471a0515031a2735273807350735371a34184a787a375a1a471a341 box27686_24_gram1543_run0_eq (box27686_24_gram1543_run32_eq)

private def box27686_24_gram1543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1543_run32 0 0 3 7 (25173532746442) false).map Grid.toRows)
private def box27686_24_gram1543_left : Option (Grid 12) := box27686_24_gram1543_leftRows.map Grid.ofRows
private theorem box27686_24_gram1543_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1543_run32 0 0 3 7 (25173532746442) false = box27686_24_gram1543_left := by decide +kernel

private def box27686_24_gram1543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1543_run32 0 0 3 7 (25173532746442) true).map Grid.toRows)
private def box27686_24_gram1543_right : Option (Grid 12) := box27686_24_gram1543_rightRows.map Grid.ofRows
private theorem box27686_24_gram1543_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1543_run32 0 0 3 7 (25173532746442) true = box27686_24_gram1543_right := by decide +kernel

private def box27686_24_gram1544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1543_left.bind (run row27686Orientation.signs 32 0x9761974096b898b661a59671a621862186b961a590a39873827382a19671a6217621a9409740914061a587a390a3a2732173a07376a2a3414031a6213270a940984061a58493a2732173a0738073914343717031a6213270))).map Grid.toRows)
private def box27686_24_gram1544_run0 : Option (Grid 12) := box27686_24_gram1544_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1544_run0_eq : (box27686_24_gram1543_left.bind (run row27686Orientation.signs 32 0x9761974096b898b661a59671a621862186b961a590a39873827382a19671a6217621a9409740914061a587a390a3a2732173a07376a2a3414031a6213270a940984061a58493a2732173a0738073914343717031a6213270)) = box27686_24_gram1544_run0 := by decide +kernel

private def box27686_24_gram1544_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1544_run0.bind (run row27686Orientation.signs 12 0x9761974096b898b661a59671a621862186b961a590a39873))).map Grid.toRows)
private def box27686_24_gram1544_run32 : Option (Grid 12) := box27686_24_gram1544_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1544_run32_eq : (box27686_24_gram1544_run0.bind (run row27686Orientation.signs 12 0x9761974096b898b661a59671a621862186b961a590a39873)) = box27686_24_gram1544_run32 := by decide +kernel

private theorem box27686_24_gram1544_run : box27686_24_gram1543_left.bind (run row27686Orientation.signs 44 0x9761974096b898b661a59671a621862186b961a590a39873827382a19671a6217621a9409740914061a587a390a3a2732173a07376a2a3414031a6213270a940984061a58493a2732173a0738073914343717031a6213270) = box27686_24_gram1544_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x9761974096b898b661a59671a621862186b961a590a39873827382a19671a6217621a9409740914061a587a390a3a2732173a07376a2a3414031a6213270a940984061a58493a2732173a0738073914343717031a6213270 box27686_24_gram1544_run0_eq (box27686_24_gram1544_run32_eq)

def box27686_24_gram1544 : Tree 12 := .close 44 0x9761974096b898b661a59671a621862186b961a590a39873827382a19671a6217621a9409740914061a587a390a3a2732173a07376a2a3414031a6213270a940984061a58493a2732173a0738073914343717031a6213270
private theorem box27686_24_gram1544_checked : box27686_24_gram1544.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1543_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1544_run (by decide +kernel)

private def box27686_24_gram1545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1543_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6987396718621762163219740914086b961a590a3987382a196719731a6217621a9409740914061a590a3a27382732173914376a24031a6213270a940984043a761a587a38493a2732173a0737031a6213270))).map Grid.toRows)
private def box27686_24_gram1545_run0 : Option (Grid 12) := box27686_24_gram1545_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1545_run0_eq : (box27686_24_gram1543_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6987396718621762163219740914086b961a590a3987382a196719731a6217621a9409740914061a590a3a27382732173914376a24031a6213270a940984043a761a587a38493a2732173a0737031a6213270)) = box27686_24_gram1545_run0 := by decide +kernel

private def box27686_24_gram1545_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1545_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b6987396718621762163219740914086b961a5))).map Grid.toRows)
private def box27686_24_gram1545_run32 : Option (Grid 12) := box27686_24_gram1545_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1545_run32_eq : (box27686_24_gram1545_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b6987396718621762163219740914086b961a5)) = box27686_24_gram1545_run32 := by decide +kernel

private theorem box27686_24_gram1545_run : box27686_24_gram1543_right.bind (run row27686Orientation.signs 45 0x63b996b8b39898b6987396718621762163219740914086b961a590a3987382a196719731a6217621a9409740914061a590a3a27382732173914376a24031a6213270a940984043a761a587a38493a2732173a0737031a6213270) = box27686_24_gram1545_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x63b996b8b39898b6987396718621762163219740914086b961a590a3987382a196719731a6217621a9409740914061a590a3a27382732173914376a24031a6213270a940984043a761a587a38493a2732173a0737031a6213270 box27686_24_gram1545_run0_eq (box27686_24_gram1545_run32_eq)

def box27686_24_gram1545 : Tree 12 := .close 45 0x63b996b8b39898b6987396718621762163219740914086b961a590a3987382a196719731a6217621a9409740914061a590a3a27382732173914376a24031a6213270a940984043a761a587a38493a2732173a0737031a6213270
private theorem box27686_24_gram1545_checked : box27686_24_gram1545.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1543_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1545_run (by decide +kernel)

def box27686_24_gram1543 : Tree 12 := .split 45 0x61a5a62161a5a2732173a62132a061a590a3a273a62132a061a5a62161a5a2732173a62132a0a94061a590a3a2732173a653635232a0a9409840632060528471a0515031a2735273807350735371a34184a787a375a1a471a341 3 7 (25173532746442) box27686_24_gram1544 box27686_24_gram1545
private theorem box27686_24_gram1543_checked : box27686_24_gram1543.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1542_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1543_run box27686_24_gram1543_left_eq box27686_24_gram1543_right_eq box27686_24_gram1544_checked box27686_24_gram1545_checked

private def box27686_24_gram1546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1542_right.bind (run row27686Orientation.signs 32 0x9761769060a996b898b697a390a3987360529671a0515031a62186217621a9409740914086b961a5a67597a381a390a3987396715371a05150314031a6217621a9409740914043a761a597a387a375a390a3a273827352732173914376925371a051a34150314031a62192a032a0a9409840974043a761a5a67587a375a390a380a3a2732173a073a65363525371a3415041a031403132a0a94084a743a787a3a2735273a07375a1a471a341))).map Grid.toRows)
private def box27686_24_gram1546_run0 : Option (Grid 12) := box27686_24_gram1546_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1546_run0_eq : (box27686_24_gram1542_right.bind (run row27686Orientation.signs 32 0x9761769060a996b898b697a390a3987360529671a0515031a62186217621a9409740914086b961a5a67597a381a390a3987396715371a05150314031a6217621a9409740914043a761a597a387a375a390a3a273827352732173914376925371a051a34150314031a62192a032a0a9409840974043a761a5a67587a375a390a380a3a2732173a073a65363525371a3415041a031403132a0a94084a743a787a3a2735273a07375a1a471a341)) = box27686_24_gram1546_run0 := by decide +kernel

private def box27686_24_gram1546_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1546_run0.bind (run row27686Orientation.signs 32 0x9761769060a996b898b697a390a3987360529671a0515031a62186217621a9409740914086b961a5a67597a381a390a3987396715371a05150314031a6217621a9409740914043a761a597a387a375a390a3a273827352732173914376925371a051a34150314031a62192a0))).map Grid.toRows)
private def box27686_24_gram1546_run32 : Option (Grid 12) := box27686_24_gram1546_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1546_run32_eq : (box27686_24_gram1546_run0.bind (run row27686Orientation.signs 32 0x9761769060a996b898b697a390a3987360529671a0515031a62186217621a9409740914086b961a5a67597a381a390a3987396715371a05150314031a6217621a9409740914043a761a597a387a375a390a3a273827352732173914376925371a051a34150314031a62192a0)) = box27686_24_gram1546_run32 := by decide +kernel

private def box27686_24_gram1546_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1546_run32.bind (run row27686Orientation.signs 22 0x9761769060a996b898b697a390a3987360529671a0515031a62186217621a9409740914086b961a5a67597a3))).map Grid.toRows)
private def box27686_24_gram1546_run64 : Option (Grid 12) := box27686_24_gram1546_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1546_run64_eq : (box27686_24_gram1546_run32.bind (run row27686Orientation.signs 22 0x9761769060a996b898b697a390a3987360529671a0515031a62186217621a9409740914086b961a5a67597a3)) = box27686_24_gram1546_run64 := by decide +kernel

private theorem box27686_24_gram1546_run : box27686_24_gram1542_right.bind (run row27686Orientation.signs 86 0x9761769060a996b898b697a390a3987360529671a0515031a62186217621a9409740914086b961a5a67597a381a390a3987396715371a05150314031a6217621a9409740914043a761a597a387a375a390a3a273827352732173914376925371a051a34150314031a62192a032a0a9409840974043a761a5a67587a375a390a380a3a2732173a073a65363525371a3415041a031403132a0a94084a743a787a3a2735273a07375a1a471a341) = box27686_24_gram1546_run64 :=
  run_from_eq row27686Orientation.signs 32 54 0x9761769060a996b898b697a390a3987360529671a0515031a62186217621a9409740914086b961a5a67597a381a390a3987396715371a05150314031a6217621a9409740914043a761a597a387a375a390a3a273827352732173914376925371a051a34150314031a62192a032a0a9409840974043a761a5a67587a375a390a380a3a2732173a073a65363525371a3415041a031403132a0a94084a743a787a3a2735273a07375a1a471a341 box27686_24_gram1546_run0_eq (run_from_eq row27686Orientation.signs 32 22 0x9761769060a996b898b697a390a3987360529671a0515031a62186217621a9409740914086b961a5a67597a381a390a3987396715371a05150314031a6217621a9409740914043a761a597a387a375a390a3a273827352732173914376925371a051a34150314031a62192a0 box27686_24_gram1546_run32_eq (box27686_24_gram1546_run64_eq))

def box27686_24_gram1546 : Tree 12 := .close 86 0x9761769060a996b898b697a390a3987360529671a0515031a62186217621a9409740914086b961a5a67597a381a390a3987396715371a05150314031a6217621a9409740914043a761a597a387a375a390a3a273827352732173914376925371a051a34150314031a62192a032a0a9409840974043a761a5a67587a375a390a380a3a2732173a073a65363525371a3415041a031403132a0a94084a743a787a3a2735273a07375a1a471a341
private theorem box27686_24_gram1546_checked : box27686_24_gram1546.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1542_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1546_run (by decide +kernel)

def box27686_24_gram1542 : Tree 12 := .split 9 0x63729731403132709143a471537143717031 1 10 (151587809946824) box27686_24_gram1543 box27686_24_gram1546
private theorem box27686_24_gram1542_checked : box27686_24_gram1542.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1534_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1542_run box27686_24_gram1542_left_eq box27686_24_gram1542_right_eq box27686_24_gram1543_checked box27686_24_gram1546_checked

def box27686_24_gram1534 : Tree 12 := .split 0 0x0 1 7 (-83406183512807) box27686_24_gram1535 box27686_24_gram1542
theorem box27686_24_gram1534_checked : box27686_24_gram1534.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1533_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1534_run box27686_24_gram1534_left_eq box27686_24_gram1534_right_eq box27686_24_gram1535_checked box27686_24_gram1542_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
