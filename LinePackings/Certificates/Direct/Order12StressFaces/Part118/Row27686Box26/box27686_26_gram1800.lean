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
private def box27686_26_gram1800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1784_right.bind (run row27686Orientation.signs 4 0x4031507343717031))).map Grid.toRows)
private def box27686_26_gram1800_run0 : Option (Grid 12) := box27686_26_gram1800_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1800_run0_eq : (box27686_26_gram1784_right.bind (run row27686Orientation.signs 4 0x4031507343717031)) = box27686_26_gram1800_run0 := by decide +kernel

private theorem box27686_26_gram1800_run : box27686_26_gram1784_right.bind (run row27686Orientation.signs 4 0x4031507343717031) = box27686_26_gram1800_run0 :=
  box27686_26_gram1800_run0_eq

private def box27686_26_gram1800_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1800_run0 0 0 1 10 (152183712950925) false).map Grid.toRows)
private def box27686_26_gram1800_left : Option (Grid 12) := box27686_26_gram1800_leftRows.map Grid.ofRows
private theorem box27686_26_gram1800_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1800_run0 0 0 1 10 (152183712950925) false = box27686_26_gram1800_left := by decide +kernel

private def box27686_26_gram1800_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1800_run0 0 0 1 10 (152183712950925) true).map Grid.toRows)
private def box27686_26_gram1800_right : Option (Grid 12) := box27686_26_gram1800_rightRows.map Grid.ofRows
private theorem box27686_26_gram1800_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1800_run0 0 0 1 10 (152183712950925) true = box27686_26_gram1800_right := by decide +kernel

private def box27686_26_gram1801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1800_left.bind (run row27686Orientation.signs 3 0x87a3a341a051))).map Grid.toRows)
private def box27686_26_gram1801_run0 : Option (Grid 12) := box27686_26_gram1801_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1801_run0_eq : (box27686_26_gram1800_left.bind (run row27686Orientation.signs 3 0x87a3a341a051)) = box27686_26_gram1801_run0 := by decide +kernel

private theorem box27686_26_gram1801_run : box27686_26_gram1800_left.bind (run row27686Orientation.signs 3 0x87a3a341a051) = box27686_26_gram1801_run0 :=
  box27686_26_gram1801_run0_eq

private def box27686_26_gram1801_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1801_run0 0 0 1 7 (-106530594058021) false).map Grid.toRows)
private def box27686_26_gram1801_left : Option (Grid 12) := box27686_26_gram1801_leftRows.map Grid.ofRows
private theorem box27686_26_gram1801_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1801_run0 0 0 1 7 (-106530594058021) false = box27686_26_gram1801_left := by decide +kernel

private def box27686_26_gram1801_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1801_run0 0 0 1 7 (-106530594058021) true).map Grid.toRows)
private def box27686_26_gram1801_right : Option (Grid 12) := box27686_26_gram1801_rightRows.map Grid.ofRows
private theorem box27686_26_gram1801_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1801_run0 0 0 1 7 (-106530594058021) true = box27686_26_gram1801_right := by decide +kernel

private def box27686_26_gram1802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1801_left.bind (run row27686Orientation.signs 20 0x93a898a39873a341a490a940974087a390a3a983a341a940984084a78493a0738073a47143717031))).map Grid.toRows)
private def box27686_26_gram1802_run0 : Option (Grid 12) := box27686_26_gram1802_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1802_run0_eq : (box27686_26_gram1801_left.bind (run row27686Orientation.signs 20 0x93a898a39873a341a490a940974087a390a3a983a341a940984084a78493a0738073a47143717031)) = box27686_26_gram1802_run0 := by decide +kernel

private theorem box27686_26_gram1802_run : box27686_26_gram1801_left.bind (run row27686Orientation.signs 20 0x93a898a39873a341a490a940974087a390a3a983a341a940984084a78493a0738073a47143717031) = box27686_26_gram1802_run0 :=
  box27686_26_gram1802_run0_eq

def box27686_26_gram1802 : Tree 12 := .close 20 0x93a898a39873a341a490a940974087a390a3a983a341a940984084a78493a0738073a47143717031
private theorem box27686_26_gram1802_checked : box27686_26_gram1802.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1801_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1802_run (by decide +kernel)

private def box27686_26_gram1803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1801_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b281b7a852b6b1a5b375b265ba73b573b2738273b1732173b73232a0b7a852b6b265b2a3b573a2735273ba92b79232a0b3a9b7a8b198b1a5b26592a387938193b573a27352739173ba92b792b26592a3b573b79292a032a0a940b7a8b26592a390a3ba83b573a2735273b3a9b7a8ba83b78332a0a94097409140b3a9b39897a390a38793a9839873a27332a0a9409840974087a390a380a3a983a2739273a0735371a34140313270a940984084a78493a073807375a1a47143717031))).map Grid.toRows)
private def box27686_26_gram1803_run0 : Option (Grid 12) := box27686_26_gram1803_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1803_run0_eq : (box27686_26_gram1801_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b281b7a852b6b1a5b375b265ba73b573b2738273b1732173b73232a0b7a852b6b265b2a3b573a2735273ba92b79232a0b3a9b7a8b198b1a5b26592a387938193b573a27352739173ba92b792b26592a3b573b79292a032a0a940b7a8b26592a390a3ba83b573a2735273b3a9b7a8ba83b78332a0a94097409140b3a9b39897a390a38793a9839873a27332a0a9409840974087a390a380a3a983a2739273a0735371a34140313270a940984084a78493a073807375a1a47143717031)) = box27686_26_gram1803_run0 := by decide +kernel

private def box27686_26_gram1803_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1803_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b281b7a852b6b1a5b375b265ba73b573b2738273b1732173b73232a0b7a852b6b265b2a3b573a2735273ba92b79232a0b3a9b7a8b198b1a5b26592a387938193b573a27352739173ba92b792b26592a3b573b79292a032a0a940b7a8b26592a390a3ba83b573a2735273b3a9b7a8ba83b78332a0a94097409140b3a9))).map Grid.toRows)
private def box27686_26_gram1803_run32 : Option (Grid 12) := box27686_26_gram1803_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1803_run32_eq : (box27686_26_gram1803_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b281b7a852b6b1a5b375b265ba73b573b2738273b1732173b73232a0b7a852b6b265b2a3b573a2735273ba92b79232a0b3a9b7a8b198b1a5b26592a387938193b573a27352739173ba92b792b26592a3b573b79292a032a0a940b7a8b26592a390a3ba83b573a2735273b3a9b7a8ba83b78332a0a94097409140b3a9)) = box27686_26_gram1803_run32 := by decide +kernel

private def box27686_26_gram1803_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1803_run32.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b281b7a852b6b1a5b375b265ba73b573b2738273b1732173b73232a0b7a852b6b265b2a3b573a2735273ba92b79232a0b3a9b7a8b198b1a5b26592a3))).map Grid.toRows)
private def box27686_26_gram1803_run64 : Option (Grid 12) := box27686_26_gram1803_run64Rows.map Grid.ofRows
private theorem box27686_26_gram1803_run64_eq : (box27686_26_gram1803_run32.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b281b7a852b6b1a5b375b265ba73b573b2738273b1732173b73232a0b7a852b6b265b2a3b573a2735273ba92b79232a0b3a9b7a8b198b1a5b26592a3)) = box27686_26_gram1803_run64 := by decide +kernel

private def box27686_26_gram1803_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1803_run64.bind (run row27686Orientation.signs 4 0xb265b573b273b753))).map Grid.toRows)
private def box27686_26_gram1803_run96 : Option (Grid 12) := box27686_26_gram1803_run96Rows.map Grid.ofRows
private theorem box27686_26_gram1803_run96_eq : (box27686_26_gram1803_run64.bind (run row27686Orientation.signs 4 0xb265b573b273b753)) = box27686_26_gram1803_run96 := by decide +kernel

private theorem box27686_26_gram1803_run : box27686_26_gram1801_right.bind (run row27686Orientation.signs 100 0xb265b573b273b753b562b732b281b7a852b6b1a5b375b265ba73b573b2738273b1732173b73232a0b7a852b6b265b2a3b573a2735273ba92b79232a0b3a9b7a8b198b1a5b26592a387938193b573a27352739173ba92b792b26592a3b573b79292a032a0a940b7a8b26592a390a3ba83b573a2735273b3a9b7a8ba83b78332a0a94097409140b3a9b39897a390a38793a9839873a27332a0a9409840974087a390a380a3a983a2739273a0735371a34140313270a940984084a78493a073807375a1a47143717031) = box27686_26_gram1803_run96 :=
  run_from_eq row27686Orientation.signs 32 68 0xb265b573b273b753b562b732b281b7a852b6b1a5b375b265ba73b573b2738273b1732173b73232a0b7a852b6b265b2a3b573a2735273ba92b79232a0b3a9b7a8b198b1a5b26592a387938193b573a27352739173ba92b792b26592a3b573b79292a032a0a940b7a8b26592a390a3ba83b573a2735273b3a9b7a8ba83b78332a0a94097409140b3a9b39897a390a38793a9839873a27332a0a9409840974087a390a380a3a983a2739273a0735371a34140313270a940984084a78493a073807375a1a47143717031 box27686_26_gram1803_run0_eq (run_from_eq row27686Orientation.signs 32 36 0xb265b573b273b753b562b732b281b7a852b6b1a5b375b265ba73b573b2738273b1732173b73232a0b7a852b6b265b2a3b573a2735273ba92b79232a0b3a9b7a8b198b1a5b26592a387938193b573a27352739173ba92b792b26592a3b573b79292a032a0a940b7a8b26592a390a3ba83b573a2735273b3a9b7a8ba83b78332a0a94097409140b3a9 box27686_26_gram1803_run32_eq (run_from_eq row27686Orientation.signs 32 4 0xb265b573b273b753b562b732b281b7a852b6b1a5b375b265ba73b573b2738273b1732173b73232a0b7a852b6b265b2a3b573a2735273ba92b79232a0b3a9b7a8b198b1a5b26592a3 box27686_26_gram1803_run64_eq (box27686_26_gram1803_run96_eq)))

def box27686_26_gram1803 : Tree 12 := .close 100 0xb265b573b273b753b562b732b281b7a852b6b1a5b375b265ba73b573b2738273b1732173b73232a0b7a852b6b265b2a3b573a2735273ba92b79232a0b3a9b7a8b198b1a5b26592a387938193b573a27352739173ba92b792b26592a3b573b79292a032a0a940b7a8b26592a390a3ba83b573a2735273b3a9b7a8ba83b78332a0a94097409140b3a9b39897a390a38793a9839873a27332a0a9409840974087a390a380a3a983a2739273a0735371a34140313270a940984084a78493a073807375a1a47143717031
private theorem box27686_26_gram1803_checked : box27686_26_gram1803.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1801_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1803_run (by decide +kernel)

def box27686_26_gram1801 : Tree 12 := .split 3 0x87a3a341a051 1 7 (-106530594058021) box27686_26_gram1802 box27686_26_gram1803
private theorem box27686_26_gram1801_checked : box27686_26_gram1801.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1800_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1801_run box27686_26_gram1801_left_eq box27686_26_gram1801_right_eq box27686_26_gram1802_checked box27686_26_gram1803_checked

private def box27686_26_gram1804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1800_right.bind (run row27686Orientation.signs 32 0xa27332a0a27332a0a27332a0a27332a0a27332a0a27375a3a34132a043a75371a341984043a775a38493a273a07380735371a3413270984084a743a787a375a380a370a3a471a051a341))).map Grid.toRows)
private def box27686_26_gram1804_run0 : Option (Grid 12) := box27686_26_gram1804_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1804_run0_eq : (box27686_26_gram1800_right.bind (run row27686Orientation.signs 32 0xa27332a0a27332a0a27332a0a27332a0a27332a0a27375a3a34132a043a75371a341984043a775a38493a273a07380735371a3413270984084a743a787a375a380a370a3a471a051a341)) = box27686_26_gram1804_run0 := by decide +kernel

private def box27686_26_gram1804_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1804_run0.bind (run row27686Orientation.signs 5 0xa27332a0a27332a0a273))).map Grid.toRows)
private def box27686_26_gram1804_run32 : Option (Grid 12) := box27686_26_gram1804_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1804_run32_eq : (box27686_26_gram1804_run0.bind (run row27686Orientation.signs 5 0xa27332a0a27332a0a273)) = box27686_26_gram1804_run32 := by decide +kernel

private theorem box27686_26_gram1804_run : box27686_26_gram1800_right.bind (run row27686Orientation.signs 37 0xa27332a0a27332a0a27332a0a27332a0a27332a0a27375a3a34132a043a75371a341984043a775a38493a273a07380735371a3413270984084a743a787a375a380a370a3a471a051a341) = box27686_26_gram1804_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xa27332a0a27332a0a27332a0a27332a0a27332a0a27375a3a34132a043a75371a341984043a775a38493a273a07380735371a3413270984084a743a787a375a380a370a3a471a051a341 box27686_26_gram1804_run0_eq (box27686_26_gram1804_run32_eq)

private def box27686_26_gram1804_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1804_run32 0 0 1 7 (-106530594058021) false).map Grid.toRows)
private def box27686_26_gram1804_left : Option (Grid 12) := box27686_26_gram1804_leftRows.map Grid.ofRows
private theorem box27686_26_gram1804_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1804_run32 0 0 1 7 (-106530594058021) false = box27686_26_gram1804_left := by decide +kernel

private def box27686_26_gram1804_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1804_run32 0 0 1 7 (-106530594058021) true).map Grid.toRows)
private def box27686_26_gram1804_right : Option (Grid 12) := box27686_26_gram1804_rightRows.map Grid.ofRows
private theorem box27686_26_gram1804_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1804_run32 0 0 1 7 (-106530594058021) true = box27686_26_gram1804_right := by decide +kernel

private def box27686_26_gram1805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1804_left.bind (run row27686Orientation.signs 32 0x63b8b39898b698739673637186217621632132a0974086b961a587a396a381939873827391732173a07390736352a341a62132a09670a9409740914061a5a675437587a375a390a370a3a27352732173a073a65376536352605254715371a34154315031403132a0a94075a3a2735273a0736372a47163715371437132717531703132a0))).map Grid.toRows)
private def box27686_26_gram1805_run0 : Option (Grid 12) := box27686_26_gram1805_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1805_run0_eq : (box27686_26_gram1804_left.bind (run row27686Orientation.signs 32 0x63b8b39898b698739673637186217621632132a0974086b961a587a396a381939873827391732173a07390736352a341a62132a09670a9409740914061a5a675437587a375a390a370a3a27352732173a073a65376536352605254715371a34154315031403132a0a94075a3a2735273a0736372a47163715371437132717531703132a0)) = box27686_26_gram1805_run0 := by decide +kernel

private def box27686_26_gram1805_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1805_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b698739673637186217621632132a0974086b961a587a396a381939873827391732173a07390736352a341a62132a09670a9409740914061a5a675437587a3))).map Grid.toRows)
private def box27686_26_gram1805_run32 : Option (Grid 12) := box27686_26_gram1805_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1805_run32_eq : (box27686_26_gram1805_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b698739673637186217621632132a0974086b961a587a396a381939873827391732173a07390736352a341a62132a09670a9409740914061a5a675437587a3)) = box27686_26_gram1805_run32 := by decide +kernel

private def box27686_26_gram1805_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1805_run32.bind (run row27686Orientation.signs 2 0x63b8b398))).map Grid.toRows)
private def box27686_26_gram1805_run64 : Option (Grid 12) := box27686_26_gram1805_run64Rows.map Grid.ofRows
private theorem box27686_26_gram1805_run64_eq : (box27686_26_gram1805_run32.bind (run row27686Orientation.signs 2 0x63b8b398)) = box27686_26_gram1805_run64 := by decide +kernel

private theorem box27686_26_gram1805_run : box27686_26_gram1804_left.bind (run row27686Orientation.signs 66 0x63b8b39898b698739673637186217621632132a0974086b961a587a396a381939873827391732173a07390736352a341a62132a09670a9409740914061a5a675437587a375a390a370a3a27352732173a073a65376536352605254715371a34154315031403132a0a94075a3a2735273a0736372a47163715371437132717531703132a0) = box27686_26_gram1805_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x63b8b39898b698739673637186217621632132a0974086b961a587a396a381939873827391732173a07390736352a341a62132a09670a9409740914061a5a675437587a375a390a370a3a27352732173a073a65376536352605254715371a34154315031403132a0a94075a3a2735273a0736372a47163715371437132717531703132a0 box27686_26_gram1805_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x63b8b39898b698739673637186217621632132a0974086b961a587a396a381939873827391732173a07390736352a341a62132a09670a9409740914061a5a675437587a3 box27686_26_gram1805_run32_eq (box27686_26_gram1805_run64_eq))

def box27686_26_gram1805 : Tree 12 := .close 66 0x63b8b39898b698739673637186217621632132a0974086b961a587a396a381939873827391732173a07390736352a341a62132a09670a9409740914061a5a675437587a375a390a370a3a27352732173a073a65376536352605254715371a34154315031403132a0a94075a3a2735273a0736372a47163715371437132717531703132a0
private theorem box27686_26_gram1805_checked : box27686_26_gram1805.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1804_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1805_run (by decide +kernel)

private def box27686_26_gram1806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1804_right.bind (run row27686Orientation.signs 32 0xa963a653632163a996b898b661a596a3a62186216321a94086b961a581939873967321739671a6217621632132a09740914061a5827376a26372a62161a590a3a62161a5a62161a5a67575a3a2739173217332a0a27332a0a27332a0a94087a3a273a073a34140319740a471637143717031))).map Grid.toRows)
private def box27686_26_gram1806_run0 : Option (Grid 12) := box27686_26_gram1806_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1806_run0_eq : (box27686_26_gram1804_right.bind (run row27686Orientation.signs 32 0xa963a653632163a996b898b661a596a3a62186216321a94086b961a581939873967321739671a6217621632132a09740914061a5827376a26372a62161a590a3a62161a5a62161a5a67575a3a2739173217332a0a27332a0a27332a0a94087a3a273a073a34140319740a471637143717031)) = box27686_26_gram1806_run0 := by decide +kernel

private def box27686_26_gram1806_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1806_run0.bind (run row27686Orientation.signs 25 0xa963a653632163a996b898b661a596a3a62186216321a94086b961a581939873967321739671a6217621632132a097409140))).map Grid.toRows)
private def box27686_26_gram1806_run32 : Option (Grid 12) := box27686_26_gram1806_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1806_run32_eq : (box27686_26_gram1806_run0.bind (run row27686Orientation.signs 25 0xa963a653632163a996b898b661a596a3a62186216321a94086b961a581939873967321739671a6217621632132a097409140)) = box27686_26_gram1806_run32 := by decide +kernel

private theorem box27686_26_gram1806_run : box27686_26_gram1804_right.bind (run row27686Orientation.signs 57 0xa963a653632163a996b898b661a596a3a62186216321a94086b961a581939873967321739671a6217621632132a09740914061a5827376a26372a62161a590a3a62161a5a62161a5a67575a3a2739173217332a0a27332a0a27332a0a94087a3a273a073a34140319740a471637143717031) = box27686_26_gram1806_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0xa963a653632163a996b898b661a596a3a62186216321a94086b961a581939873967321739671a6217621632132a09740914061a5827376a26372a62161a590a3a62161a5a62161a5a67575a3a2739173217332a0a27332a0a27332a0a94087a3a273a073a34140319740a471637143717031 box27686_26_gram1806_run0_eq (box27686_26_gram1806_run32_eq)

def box27686_26_gram1806 : Tree 12 := .close 57 0xa963a653632163a996b898b661a596a3a62186216321a94086b961a581939873967321739671a6217621632132a09740914061a5827376a26372a62161a590a3a62161a5a62161a5a67575a3a2739173217332a0a27332a0a27332a0a94087a3a273a073a34140319740a471637143717031
private theorem box27686_26_gram1806_checked : box27686_26_gram1806.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1804_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1806_run (by decide +kernel)

def box27686_26_gram1804 : Tree 12 := .split 37 0xa27332a0a27332a0a27332a0a27332a0a27332a0a27375a3a34132a043a75371a341984043a775a38493a273a07380735371a3413270984084a743a787a375a380a370a3a471a051a341 1 7 (-106530594058021) box27686_26_gram1805 box27686_26_gram1806
private theorem box27686_26_gram1804_checked : box27686_26_gram1804.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1800_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1804_run box27686_26_gram1804_left_eq box27686_26_gram1804_right_eq box27686_26_gram1805_checked box27686_26_gram1806_checked

def box27686_26_gram1800 : Tree 12 := .split 4 0x4031507343717031 1 10 (152183712950925) box27686_26_gram1801 box27686_26_gram1804
theorem box27686_26_gram1800_checked : box27686_26_gram1800.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1784_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1800_run box27686_26_gram1800_left_eq box27686_26_gram1800_right_eq box27686_26_gram1801_checked box27686_26_gram1804_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
