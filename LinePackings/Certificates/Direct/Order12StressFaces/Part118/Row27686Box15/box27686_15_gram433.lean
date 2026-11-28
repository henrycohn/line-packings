module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_15_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram432_left.bind (run row27686Orientation.signs 16 0x84938430981080a3a0314031327092308073914387a143717031437575a371a3))).map Grid.toRows)
private def box27686_15_gram433_run0 : Option (Grid 12) := box27686_15_gram433_run0Rows.map Grid.ofRows
private theorem box27686_15_gram433_run0_eq : (box27686_15_gram432_left.bind (run row27686Orientation.signs 16 0x84938430981080a3a0314031327092308073914387a143717031437575a371a3)) = box27686_15_gram433_run0 := by decide +kernel

private theorem box27686_15_gram433_run : box27686_15_gram432_left.bind (run row27686Orientation.signs 16 0x84938430981080a3a0314031327092308073914387a143717031437575a371a3) = box27686_15_gram433_run0 :=
  box27686_15_gram433_run0_eq

private def box27686_15_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram433_run0 0 0 1 10 (175058725326904) false).map Grid.toRows)
private def box27686_15_gram433_left : Option (Grid 12) := box27686_15_gram433_leftRows.map Grid.ofRows
private theorem box27686_15_gram433_left_eq : splitChild? row27686Orientation.signs box27686_15_gram433_run0 0 0 1 10 (175058725326904) false = box27686_15_gram433_left := by decide +kernel

private def box27686_15_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram433_run0 0 0 1 10 (175058725326904) true).map Grid.toRows)
private def box27686_15_gram433_right : Option (Grid 12) := box27686_15_gram433_rightRows.map Grid.ofRows
private theorem box27686_15_gram433_right_eq : splitChild? row27686Orientation.signs box27686_15_gram433_run0 0 0 1 10 (175058725326904) true = box27686_15_gram433_right := by decide +kernel

private def box27686_15_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram433_left.bind (run row27686Orientation.signs 8 0x984080a38471a03187a3a34187a1a471))).map Grid.toRows)
private def box27686_15_gram434_run0 : Option (Grid 12) := box27686_15_gram434_run0Rows.map Grid.ofRows
private theorem box27686_15_gram434_run0_eq : (box27686_15_gram433_left.bind (run row27686Orientation.signs 8 0x984080a38471a03187a3a34187a1a471)) = box27686_15_gram434_run0 := by decide +kernel

private theorem box27686_15_gram434_run : box27686_15_gram433_left.bind (run row27686Orientation.signs 8 0x984080a38471a03187a3a34187a1a471) = box27686_15_gram434_run0 :=
  box27686_15_gram434_run0_eq

private def box27686_15_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram434_run0 0 0 1 7 (-101064897350361) false).map Grid.toRows)
private def box27686_15_gram434_left : Option (Grid 12) := box27686_15_gram434_leftRows.map Grid.ofRows
private theorem box27686_15_gram434_left_eq : splitChild? row27686Orientation.signs box27686_15_gram434_run0 0 0 1 7 (-101064897350361) false = box27686_15_gram434_left := by decide +kernel

private def box27686_15_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram434_run0 0 0 1 7 (-101064897350361) true).map Grid.toRows)
private def box27686_15_gram434_right : Option (Grid 12) := box27686_15_gram434_rightRows.map Grid.ofRows
private theorem box27686_15_gram434_right_eq : splitChild? row27686Orientation.signs box27686_15_gram434_run0 0 0 1 7 (-101064897350361) true = box27686_15_gram434_right := by decide +kernel

private def box27686_15_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram434_left.bind (run row27686Orientation.signs 8 0x974087a3a3414031a471437197417031))).map Grid.toRows)
private def box27686_15_gram435_run0 : Option (Grid 12) := box27686_15_gram435_run0Rows.map Grid.ofRows
private theorem box27686_15_gram435_run0_eq : (box27686_15_gram434_left.bind (run row27686Orientation.signs 8 0x974087a3a3414031a471437197417031)) = box27686_15_gram435_run0 := by decide +kernel

private theorem box27686_15_gram435_run : box27686_15_gram434_left.bind (run row27686Orientation.signs 8 0x974087a3a3414031a471437197417031) = box27686_15_gram435_run0 :=
  box27686_15_gram435_run0_eq

private def box27686_15_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram435_run0 0 0 3 7 (-20338269811481) false).map Grid.toRows)
private def box27686_15_gram435_left : Option (Grid 12) := box27686_15_gram435_leftRows.map Grid.ofRows
private theorem box27686_15_gram435_left_eq : splitChild? row27686Orientation.signs box27686_15_gram435_run0 0 0 3 7 (-20338269811481) false = box27686_15_gram435_left := by decide +kernel

private def box27686_15_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram435_run0 0 0 3 7 (-20338269811481) true).map Grid.toRows)
private def box27686_15_gram435_right : Option (Grid 12) := box27686_15_gram435_rightRows.map Grid.ofRows
private theorem box27686_15_gram435_right_eq : splitChild? row27686Orientation.signs box27686_15_gram435_run0 0 0 3 7 (-20338269811481) true = box27686_15_gram435_right := by decide +kernel

private def box27686_15_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram435_left.bind (run row27686Orientation.signs 23 0x52b6b2a3b573a2735273ba81b781b398b198b794b193978398739173327097409140b3a887a375a3a37153717031))).map Grid.toRows)
private def box27686_15_gram436_run0 : Option (Grid 12) := box27686_15_gram436_run0Rows.map Grid.ofRows
private theorem box27686_15_gram436_run0_eq : (box27686_15_gram435_left.bind (run row27686Orientation.signs 23 0x52b6b2a3b573a2735273ba81b781b398b198b794b193978398739173327097409140b3a887a375a3a37153717031)) = box27686_15_gram436_run0 := by decide +kernel

private theorem box27686_15_gram436_run : box27686_15_gram435_left.bind (run row27686Orientation.signs 23 0x52b6b2a3b573a2735273ba81b781b398b198b794b193978398739173327097409140b3a887a375a3a37153717031) = box27686_15_gram436_run0 :=
  box27686_15_gram436_run0_eq

def box27686_15_gram436 : Tree 12 := .close 23 0x52b6b2a3b573a2735273ba81b781b398b198b794b193978398739173327097409140b3a887a375a3a37153717031
private theorem box27686_15_gram436_checked : box27686_15_gram436.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram435_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram436_run (by decide +kernel)

private def box27686_15_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram435_right.bind (run row27686Orientation.signs 32 0xb753b562b732b7a8b2a852b6b265b2a3b5738273ba81b781b7a8b398b1988793b193ba839873a27352739173327097409140b39887a375a381a39873a37153717031))).map Grid.toRows)
private def box27686_15_gram437_run0 : Option (Grid 12) := box27686_15_gram437_run0Rows.map Grid.ofRows
private theorem box27686_15_gram437_run0_eq : (box27686_15_gram435_right.bind (run row27686Orientation.signs 32 0xb753b562b732b7a8b2a852b6b265b2a3b5738273ba81b781b7a8b398b1988793b193ba839873a27352739173327097409140b39887a375a381a39873a37153717031)) = box27686_15_gram437_run0 := by decide +kernel

private def box27686_15_gram437_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram437_run0.bind (run row27686Orientation.signs 1 0xb753))).map Grid.toRows)
private def box27686_15_gram437_run32 : Option (Grid 12) := box27686_15_gram437_run32Rows.map Grid.ofRows
private theorem box27686_15_gram437_run32_eq : (box27686_15_gram437_run0.bind (run row27686Orientation.signs 1 0xb753)) = box27686_15_gram437_run32 := by decide +kernel

private theorem box27686_15_gram437_run : box27686_15_gram435_right.bind (run row27686Orientation.signs 33 0xb753b562b732b7a8b2a852b6b265b2a3b5738273ba81b781b7a8b398b1988793b193ba839873a27352739173327097409140b39887a375a381a39873a37153717031) = box27686_15_gram437_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xb753b562b732b7a8b2a852b6b265b2a3b5738273ba81b781b7a8b398b1988793b193ba839873a27352739173327097409140b39887a375a381a39873a37153717031 box27686_15_gram437_run0_eq (box27686_15_gram437_run32_eq)

def box27686_15_gram437 : Tree 12 := .close 33 0xb753b562b732b7a8b2a852b6b265b2a3b5738273ba81b781b7a8b398b1988793b193ba839873a27352739173327097409140b39887a375a381a39873a37153717031
private theorem box27686_15_gram437_checked : box27686_15_gram437.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram435_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram437_run (by decide +kernel)

def box27686_15_gram435 : Tree 12 := .split 8 0x974087a3a3414031a471437197417031 3 7 (-20338269811481) box27686_15_gram436 box27686_15_gram437
private theorem box27686_15_gram435_checked : box27686_15_gram435.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram434_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram435_run box27686_15_gram435_left_eq box27686_15_gram435_right_eq box27686_15_gram436_checked box27686_15_gram437_checked

private def box27686_15_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram434_right.bind (run row27686Orientation.signs 32 0x976196b898b696a561a5a6757692956276328621a690914086b996b861a5a65363526052862196a092a032a086b961a5a67597a392a321a390a3a273827352732173a65363526052763296a032a0a94090a3a2735273a6536352605232a0a9409840632090a380a350a39573a27352738073605287a18471a03132a0a940974087a381a390a3a2735273a073a371a03170315031403132a0a940a6758493a273a07375a173a1a471a3715371437197417031))).map Grid.toRows)
private def box27686_15_gram438_run0 : Option (Grid 12) := box27686_15_gram438_run0Rows.map Grid.ofRows
private theorem box27686_15_gram438_run0_eq : (box27686_15_gram434_right.bind (run row27686Orientation.signs 32 0x976196b898b696a561a5a6757692956276328621a690914086b996b861a5a65363526052862196a092a032a086b961a5a67597a392a321a390a3a273827352732173a65363526052763296a032a0a94090a3a2735273a6536352605232a0a9409840632090a380a350a39573a27352738073605287a18471a03132a0a940974087a381a390a3a2735273a073a371a03170315031403132a0a940a6758493a273a07375a173a1a471a3715371437197417031)) = box27686_15_gram438_run0 := by decide +kernel

private def box27686_15_gram438_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram438_run0.bind (run row27686Orientation.signs 32 0x976196b898b696a561a5a6757692956276328621a690914086b996b861a5a65363526052862196a092a032a086b961a5a67597a392a321a390a3a273827352732173a65363526052763296a032a0a94090a3a2735273a6536352605232a0a9409840632090a380a350a39573a27352738073))).map Grid.toRows)
private def box27686_15_gram438_run32 : Option (Grid 12) := box27686_15_gram438_run32Rows.map Grid.ofRows
private theorem box27686_15_gram438_run32_eq : (box27686_15_gram438_run0.bind (run row27686Orientation.signs 32 0x976196b898b696a561a5a6757692956276328621a690914086b996b861a5a65363526052862196a092a032a086b961a5a67597a392a321a390a3a273827352732173a65363526052763296a032a0a94090a3a2735273a6536352605232a0a9409840632090a380a350a39573a27352738073)) = box27686_15_gram438_run32 := by decide +kernel

private def box27686_15_gram438_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram438_run32.bind (run row27686Orientation.signs 25 0x976196b898b696a561a5a6757692956276328621a690914086b996b861a5a65363526052862196a092a032a086b961a5a675))).map Grid.toRows)
private def box27686_15_gram438_run64 : Option (Grid 12) := box27686_15_gram438_run64Rows.map Grid.ofRows
private theorem box27686_15_gram438_run64_eq : (box27686_15_gram438_run32.bind (run row27686Orientation.signs 25 0x976196b898b696a561a5a6757692956276328621a690914086b996b861a5a65363526052862196a092a032a086b961a5a675)) = box27686_15_gram438_run64 := by decide +kernel

private theorem box27686_15_gram438_run : box27686_15_gram434_right.bind (run row27686Orientation.signs 89 0x976196b898b696a561a5a6757692956276328621a690914086b996b861a5a65363526052862196a092a032a086b961a5a67597a392a321a390a3a273827352732173a65363526052763296a032a0a94090a3a2735273a6536352605232a0a9409840632090a380a350a39573a27352738073605287a18471a03132a0a940974087a381a390a3a2735273a073a371a03170315031403132a0a940a6758493a273a07375a173a1a471a3715371437197417031) = box27686_15_gram438_run64 :=
  run_from_eq row27686Orientation.signs 32 57 0x976196b898b696a561a5a6757692956276328621a690914086b996b861a5a65363526052862196a092a032a086b961a5a67597a392a321a390a3a273827352732173a65363526052763296a032a0a94090a3a2735273a6536352605232a0a9409840632090a380a350a39573a27352738073605287a18471a03132a0a940974087a381a390a3a2735273a073a371a03170315031403132a0a940a6758493a273a07375a173a1a471a3715371437197417031 box27686_15_gram438_run0_eq (run_from_eq row27686Orientation.signs 32 25 0x976196b898b696a561a5a6757692956276328621a690914086b996b861a5a65363526052862196a092a032a086b961a5a67597a392a321a390a3a273827352732173a65363526052763296a032a0a94090a3a2735273a6536352605232a0a9409840632090a380a350a39573a27352738073 box27686_15_gram438_run32_eq (box27686_15_gram438_run64_eq))

def box27686_15_gram438 : Tree 12 := .close 89 0x976196b898b696a561a5a6757692956276328621a690914086b996b861a5a65363526052862196a092a032a086b961a5a67597a392a321a390a3a273827352732173a65363526052763296a032a0a94090a3a2735273a6536352605232a0a9409840632090a380a350a39573a27352738073605287a18471a03132a0a940974087a381a390a3a2735273a073a371a03170315031403132a0a940a6758493a273a07375a173a1a471a3715371437197417031
private theorem box27686_15_gram438_checked : box27686_15_gram438.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram434_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram438_run (by decide +kernel)

def box27686_15_gram434 : Tree 12 := .split 8 0x984080a38471a03187a3a34187a1a471 1 7 (-101064897350361) box27686_15_gram435 box27686_15_gram438
private theorem box27686_15_gram434_checked : box27686_15_gram434.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram433_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram434_run box27686_15_gram434_left_eq box27686_15_gram434_right_eq box27686_15_gram435_checked box27686_15_gram438_checked

private def box27686_15_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram433_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_15_gram439_run0 : Option (Grid 12) := box27686_15_gram439_run0Rows.map Grid.ofRows
private theorem box27686_15_gram439_run0_eq : (box27686_15_gram433_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_15_gram439_run0 := by decide +kernel

private theorem box27686_15_gram439_run : box27686_15_gram433_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_15_gram439_run0 :=
  box27686_15_gram439_run0_eq

def box27686_15_gram439 : Tree 12 := .close 1 0xa031
private theorem box27686_15_gram439_checked : box27686_15_gram439.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram433_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram439_run (by decide +kernel)

def box27686_15_gram433 : Tree 12 := .split 16 0x84938430981080a3a0314031327092308073914387a143717031437575a371a3 1 10 (175058725326904) box27686_15_gram434 box27686_15_gram439
theorem box27686_15_gram433_checked : box27686_15_gram433.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram432_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram433_run box27686_15_gram433_left_eq box27686_15_gram433_right_eq box27686_15_gram434_checked box27686_15_gram439_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
